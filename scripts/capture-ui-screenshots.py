#!/usr/bin/env python3
"""
Reusable headless UI screenshot runner for Distill's Lean Proof Reader & Sandbox.

Starts the Lean WebSocket relay (`relay/server.ts`) and SvelteKit preview server
(`vite preview`), opens `/e2e-lean` in headless Chromium, waits for live Lean 4
elaboration + `Distill.inspect`, and captures crisp screenshots of key UI states:

  1. 01-english-proof.png          — English proof with Live Preview, Verified badge, & Proof Context
  2. 02-paired-lean-and-details.png — Paired Lean tactics toggled on + expandable automation details
  3. 03-inline-edit.png            — Direct inline English editing (`Save -> Lean` / `Keep Eng`)
  4. 04-converted-and-tree.png     — Set union hierarchical proof tree with branch expansion & goal context

Usage:
  python3 scripts/capture-ui-screenshots.py [--out <dir>] [--port 4173] [--relay-port 8081]
"""

import argparse
import os
import shutil
import socket
import subprocess
import sys
import time
from pathlib import Path

from selenium import webdriver
from selenium.webdriver.chrome.options import Options
from selenium.webdriver.chrome.service import Service
from selenium.webdriver.common.by import By
from selenium.webdriver.support import expected_conditions as EC
from selenium.webdriver.support.ui import Select, WebDriverWait

REPO_ROOT = Path(__file__).resolve().parent.parent


def find_node_bin() -> str:
    """Find Node >= 22 (required for native TS stripping and Vite 8)."""
    candidates = [
        os.environ.get("NODE_BIN"),
        "/tmp/node22/bin/node",
        shutil.which("node"),
    ]
    for cand in candidates:
        if not cand or not Path(cand).is_file():
            continue
        try:
            ver = subprocess.check_output([cand, "-v"], text=True).strip()
            major = int(ver.lstrip("v").split(".")[0])
            if major >= 22:
                return cand
        except Exception:
            continue
    return shutil.which("node") or "node"


def wait_for_port(host: str, port: int, timeout: float = 25.0) -> None:
    deadline = time.time() + timeout
    while time.time() < deadline:
        family = socket.AF_INET6 if ":" in host else socket.AF_INET
        with socket.socket(family, socket.SOCK_STREAM) as sock:
            sock.settimeout(0.5)
            if sock.connect_ex((host, port)) == 0:
                return
        time.sleep(0.25)
    raise TimeoutError(f"Timed out waiting for {host}:{port}")


def build_env(node_bin: str, relay_port: int) -> dict[str, str]:
    env = os.environ.copy()
    path_parts = [str(Path(node_bin).parent), str(Path.home() / ".elan" / "bin")]
    if env.get("PATH"):
        path_parts.append(env["PATH"])
    env["PATH"] = ":".join(path_parts)
    env["LEAN_RELAY_PORT"] = str(relay_port)
    return env


def create_driver(width: int, height: int) -> webdriver.Chrome:
    opts = Options()
    opts.add_argument("--headless=new")
    opts.add_argument("--no-sandbox")
    opts.add_argument("--disable-dev-shm-usage")
    opts.add_argument("--disable-gpu")
    opts.add_argument("--no-proxy-server")
    opts.add_argument(f"--window-size={width},{height}")
    opts.add_argument("--force-device-scale-factor=2")
    chrome_bin = shutil.which("chromium") or shutil.which("google-chrome")
    if chrome_bin:
        opts.binary_location = chrome_bin
    driver_bin = shutil.which("chromedriver")
    service = Service(executable_path=driver_bin) if driver_bin else Service()
    return webdriver.Chrome(service=service, options=opts)


def wait_for_verified_steps(driver: webdriver.Chrome, timeout: float = 45.0) -> None:
    WebDriverWait(driver, timeout).until(
        lambda d: len(d.find_elements(By.CSS_SELECTOR, ".step-item")) > 0
        and len(d.find_elements(By.CSS_SELECTOR, ".verify-verified")) > 0
    )
    time.sleep(0.6)


def main() -> int:
    parser = argparse.ArgumentParser(description="Capture Distill UI screenshots via headless Chromium")
    parser.add_argument("--out", default=str(REPO_ROOT / "screenshots"), help="Output directory for PNGs")
    parser.add_argument("--port", type=int, default=4173, help="SvelteKit preview server port")
    parser.add_argument("--relay-port", type=int, default=8081, help="Lean WebSocket relay port")
    parser.add_argument("--width", type=int, default=1440, help="Viewport width")
    parser.add_argument("--height", type=int, default=900, help="Viewport height")
    args = parser.parse_args()

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)

    node_bin = find_node_bin()
    env = build_env(node_bin, args.relay_port)

    relay_proc = None
    web_proc = None
    driver = None

    try:
        print(f"Starting Lean relay on 127.0.0.1:{args.relay_port} using {node_bin}...")
        relay_proc = subprocess.Popen(
            [node_bin, "--experimental-strip-types", "relay/server.ts"],
            cwd=REPO_ROOT,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        wait_for_port("127.0.0.1", args.relay_port, timeout=15.0)

        vite_bin = str(REPO_ROOT / "node_modules" / ".bin" / "vite")
        print(f"Starting Vite preview on 127.0.0.1:{args.port}...")
        web_proc = subprocess.Popen(
            [node_bin, vite_bin, "preview", "--host", "::1", "--port", str(args.port), "--strictPort"],
            cwd=REPO_ROOT,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        wait_for_port("::1", args.port, timeout=20.0)

        driver = create_driver(args.width, args.height)
        url = f"http://[::1]:{args.port}/e2e-lean"
        print(f"Opening {url}...")
        driver.get(url)
        try:
            wait_for_verified_steps(driver, timeout=45.0)
        except Exception:
            driver.save_screenshot(str(out_dir / "_debug_timeout.png"))
            print("PAGE TITLE:", driver.title)
            print("STATUS TEXT:", [e.text for e in driver.find_elements(By.CSS_SELECTOR, ".status, .verify-badge, .notice, .empty, h1")])
            print("CONSOLE LOGS:", driver.get_log("browser")[:10] if hasattr(driver, "get_log") else "n/a")
            raise

        # Select step 2 so ProofContext shows rich live hypotheses + goal state
        steps = driver.find_elements(By.CSS_SELECTOR, ".step-row")
        if len(steps) >= 3:
            steps[2].click()
            time.sleep(0.8)

        shot1 = out_dir / "01-english-proof.png"
        driver.save_screenshot(str(shot1))
        print(f"Saved {shot1}")

        # 2. Toggle "Lean" paired-tactic display + expand "+ Details" if available
        lean_toggle = driver.find_element(By.CSS_SELECTOR, 'label[title*="paired Lean tactic"] input[type="checkbox"]')
        lean_toggle.click()
        time.sleep(0.4)
        detail_btns = driver.find_elements(By.CSS_SELECTOR, ".detail-toggle")
        if detail_btns:
            detail_btns[0].click()
            time.sleep(0.8)
        shot2 = out_dir / "02-paired-lean-and-details.png"
        driver.save_screenshot(str(shot2))
        print(f"Saved {shot2}")

        # 3. Open inline English editing on a step (via JS click on edit-btn)
        edit_btns = driver.find_elements(By.CSS_SELECTOR, ".edit-btn")
        if edit_btns:
            driver.execute_script("arguments[0].click();", edit_btns[min(1, len(edit_btns) - 1)])
            time.sleep(0.4)
        shot3 = out_dir / "03-inline-edit.png"
        driver.save_screenshot(str(shot3))
        print(f"Saved {shot3}")

        # Cancel edit, then switch to "Set theory: union & subset" sample to showcase hierarchical tree
        cancel_btns = driver.find_elements(By.XPATH, '//button[normalize-space()="Cancel"]')
        if cancel_btns:
            cancel_btns[0].click()
            time.sleep(0.3)

        select_el = driver.find_element(By.CSS_SELECTOR, 'select[aria-label="Load a sample Lean proof"]')
        Select(select_el).select_by_value("set-union")
        time.sleep(0.5)
        wait_for_verified_steps(driver)

        # Click a branch step so ProofContext displays the subgoal
        steps2 = driver.find_elements(By.CSS_SELECTOR, ".step-row")
        if len(steps2) >= 5:
            steps2[4].click()
            time.sleep(0.8)

        shot4 = out_dir / "04-hierarchical-union-tree.png"
        driver.save_screenshot(str(shot4))
        print(f"Saved {shot4}")

        return 0
    finally:
        if driver is not None:
            try:
                driver.quit()
            except Exception:
                pass
        for proc in (web_proc, relay_proc):
            if proc is not None and proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()


if __name__ == "__main__":
    sys.exit(main())
