"""Exercise the Linux Rattle project driver across reuse and release boundaries."""

import sys
import tempfile
from pathlib import Path

from projects import run


def check(binary: Path) -> None:
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        # Cross both compact thresholds and the packed token reservation.
        lines = (1, 6000, 44000, 65535, 65536)
        counts = {root / f"{n}.py": n for n in lines}
        small, medium, large, below, limit = counts
        for path, count in counts.items():
            path.write_bytes(b"x = 1\n" * count)
        broken = root / "broken.py"
        broken.write_bytes(b"x =\n")
        # Grow past the packed source reservation with one long comment.
        # A stale prefix or suffix on the next read changes the totals.
        oversized = root / "oversized.py"
        oversized.write_bytes(b"#" + b"x" * (2 * 1024 * 1024) + b"\n")
        paths = [large, medium, medium, small, broken, small, medium, large, below, limit, small, oversized, below]
        size = sum(path.stat().st_size for path in paths if path != broken)
        expected = 3 + sum(4 * counts[path] + 1 for path in paths if path in counts)
        for compact in (False, True):
            for batch in (paths, paths[::-1]):
                tokens, _, _ = run(binary, batch, [broken], size, compact=compact)
                if tokens != expected:
                    raise ValueError(f"{binary} counted {tokens} tokens, expected {expected}")
    print("Both project modes matched the accepted paths, bytes and tokens in both orders")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve(strict=True))
