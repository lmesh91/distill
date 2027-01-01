"""The servers of the browser suites: the relay to Lean, and the built site.

Each suite has ports of its own, so several can run side by side. If a server is left over, or another checkout runs the
same suite, a suite would silently test that one, so it refuses to start instead."""

import os
import socket
import subprocess
import tempfile
import time
import urllib.request
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

SUITES = ["parity", "hybrid", "block-edits", "typing", "display", "views", "review"]
PORTS = {suite: (8101 + i, 4201 + i) for i, suite in enumerate(SUITES)}


def require_free_ports(*ports: int) -> None:
    for port in ports:
        with socket.socket() as s:
            s.settimeout(1)
            if s.connect_ex(("127.0.0.1", port)) == 0:
                raise SystemExit(f"Something already listens on port {port}, perhaps from another checkout. Stop it first.")


def url_of(suite: str) -> str:
    return f"http://127.0.0.1:{PORTS[suite][1]}/e2e-lean"


def environment(relay_port: int) -> dict[str, str]:
    """`LEAN_RELAY_PORT` is read by the relay, and by `vite.config.ts` for the proxy to it."""
    home = Path.home()
    bins = [home / ".local/node22/bin", home / ".elan/toolchains/leanprover--lean4---v4.36.0/bin", home / ".elan/bin"]
    return {
        **os.environ,
        "PATH": ":".join([*map(str, bins), os.environ.get("PATH", "")]),
        "LEAN_RELAY_PORT": str(relay_port),
        "DISTILL_E2E": "1",
        "LEAN_ABORT_ON_PANIC": "1",
    }


def _wait_until_up(servers: list[subprocess.Popen], url: str, relay_port: int, timeout: float = 30) -> None:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        for server in servers:
            if server.poll() is not None:
                raise RuntimeError(f"A server ended with {server.returncode}: {' '.join(server.args)}")
        try:
            with urllib.request.urlopen(url, timeout=2), socket.create_connection(("127.0.0.1", relay_port), timeout=2):
                return
        except OSError:
            time.sleep(0.1)
    raise RuntimeError(f"Timed out waiting for {url}")


@contextmanager
def running_servers(suite: str):
    """The address of the page, with everything behind it. A panic of Lean fails the suite."""
    relay_port, preview_port = PORTS[suite]
    require_free_ports(relay_port, preview_port)
    url = url_of(suite)
    commands = [
        ["node", "--experimental-strip-types", "relay/server.ts"],
        ["node", "./node_modules/vite/bin/vite.js", "preview", "--host", "127.0.0.1", "--port", str(preview_port), "--strictPort"],
    ]
    with tempfile.TemporaryFile() as output:
        servers = [
            subprocess.Popen(command, cwd=ROOT, env=environment(relay_port), stdout=output, stderr=subprocess.STDOUT)
            for command in commands
        ]
        try:
            _wait_until_up(servers, url, relay_port)
            yield url
        finally:
            for server in servers:
                server.terminate()
            for server in servers:
                try:
                    server.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    server.kill()
                    server.wait()
            output.seek(0)
            printed = output.read().decode("utf-8", "replace")
            if "PANIC" in printed:
                raise AssertionError(f"Lean panicked:\n{printed}")
