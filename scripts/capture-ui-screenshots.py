#!/usr/bin/env python3
"""
Reusable headless UI screenshot runner for Distill's Document & Lean Proof Editor.

Starts the Lean WebSocket relay (`relay/server.ts`) and SvelteKit preview server
(`vite preview`), opens `/e2e-lean` in headless Chromium, waits for live Lean 4
elaboration + `Distill.inspect`, and captures crisp screenshots of key UI states:

  1. 01-document-default.png         — Default Obsidian-style Document mode + grouped Proof Context
  2. 02-split-synced.png             — Split mode: synced pure Lean code editor + Obsidian Document editor
  3. 03-implicit-detail-expanded.png — Deleting `By the definition of subset...` reveals expandable indented detail
  4. 04-term-mode-split.png          — Pure Lean term-mode proof informalized live into Obsidian English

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
from selenium.webdriver.common.keys import Keys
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
    env["DISTILL_E2E"] = "1"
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


def wait_for_verified(driver: webdriver.Chrome, timeout: float = 45.0) -> None:
    WebDriverWait(driver, timeout).until(
        lambda d: any("Verified" in el.text for el in d.find_elements(By.CSS_SELECTOR, ".english-editor .status-pill.ok"))
    )
    time.sleep(0.7)


def click_mode_button(driver: webdriver.Chrome, label: str) -> None:
    for btn in driver.find_elements(By.CSS_SELECTOR, ".mode-switch button"):
        if btn.text.strip() == label:
            btn.click()
            time.sleep(0.5)
            return
    raise RuntimeError(f"Mode button '{label}' not found")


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
        print(f"Starting Vite preview on [::1]:{args.port}...")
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
            wait_for_verified(driver, timeout=45.0)
        except Exception:
            driver.save_screenshot(str(out_dir / "_debug_timeout.png"))
            print("PAGE TITLE:", driver.title)
            print("STATUS:", [e.text for e in driver.find_elements(By.CSS_SELECTOR, ".status-pill, h1, .diag-pill")])
            raise

        # Place cursor on line 11 ("Because C ⊆ A ...") in Document mode so ProofContext shows grouped English context
        eng_lines = driver.find_elements(By.CSS_SELECTOR, ".english-editor .cm-line")
        if len(eng_lines) >= 11:
            eng_lines[10].click()
            time.sleep(0.9)

        # 1. Default Document mode (Obsidian-style English code editor + grouped Proof Context)
        p1 = out_dir / "01-document-default.png"
        driver.save_screenshot(str(p1))
        print(f"Saved {p1}")

        # 2. Split mode: pure Lean code editor (left) + Obsidian English document editor (right)
        click_mode_button(driver, "Split")
        time.sleep(0.8)
        p2 = out_dir / "02-split-synced.png"
        driver.save_screenshot(str(p2))
        print(f"Saved {p2}")

        # 3. Delete "By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B."
        #    in the English editor -> stays Verified, surfaces Details (1), expand to show indented detail!
        eng_lines = driver.find_elements(By.CSS_SELECTOR, ".english-editor .cm-line")
        target_line = None
        for ln in eng_lines:
            if "it suffices" in ln.text:
                target_line = ln
                break
        if target_line is not None:
            target_line.click()
            time.sleep(0.2)
            active = driver.switch_to.active_element
            # CodeMirror 6 defaultKeymap binds Mod+Shift+K to deleteLine (deletes full logical line even when wrapped)
            active.send_keys(Keys.CONTROL, Keys.SHIFT, "k")
            # Wait for Details (1) button to appear after re-elaboration
            WebDriverWait(driver, 25.0).until(
                lambda d: len(d.find_elements(By.CSS_SELECTOR, ".detail-toggle")) > 0
                and any("Verified" in el.text for el in d.find_elements(By.CSS_SELECTOR, ".english-editor .status-pill.ok"))
            )
            time.sleep(0.4)
            driver.find_element(By.CSS_SELECTOR, ".detail-toggle").click()
            time.sleep(0.6)

        p3 = out_dir / "03-implicit-detail-expanded.png"
        driver.save_screenshot(str(p3))
        print(f"Saved {p3}")

        # 4. Switch to Lean term-mode proof sample in Split mode
        select_el = driver.find_element(By.CSS_SELECTOR, ".sample-picker select")
        Select(select_el).select_by_value("term-proof")
        time.sleep(1.5)
        wait_for_verified(driver, timeout=30.0)
        p4 = out_dir / "04-term-mode-split.png"
        driver.save_screenshot(str(p4))
        print(f"Saved {p4}")

        print("All 4 screenshots captured successfully!")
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
