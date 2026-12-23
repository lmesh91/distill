"""Browser suites start their own servers. If one is left over from another checkout, a suite would
silently test that one, so it refuses to start instead."""

import socket


def require_free_ports(*ports: int) -> None:
    for port in ports:
        with socket.socket() as s:
            s.settimeout(1)
            if s.connect_ex(("127.0.0.1", port)) == 0:
                raise SystemExit(f"Something already listens on port {port}, perhaps from another checkout. Stop it first.")
