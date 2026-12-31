import subprocess
import sys

from initial import files, ranges, read
from reference import ROOT

MAX = 2 * sys.maxsize + 1


def probes():
    for parts in files():
        src = "".join(text for _, text in parts).encode()
        ts = ranges(parts)
        full = read(src)
        if full[:-7] != ts:
            raise ValueError(f"unexpected token stream for {src!r}")
        for limit, (_, start, _) in enumerate(ts):
            yield src, limit, [("token_limit", start, start)]
        for limit in (len(ts), len(ts) + 1, MAX):
            yield src, limit, full
    for src in [b"", b"main(){}", b"fn (){}", b"fn main{}", b"fn main(]{}", b"fn main()[]",
                b"fn main(){", b"fn main(){}x", b"///x\nfn main(){}", b"/*!x*/", b"//!x", b"/**x*/",
                b")/*", b"///x\r", b"fn f(){} /**", b"fn main(){} /*!", "fn λ(){}".encode(),
                b"\xff", b"#!bin\n\xed\xa0\x80", b"fn main(){}\xf0\x90\x80"]:
        for limit in [*range(len(src) + 2), MAX]:
            yield src, limit, None


def main():
    cases = list(probes())
    requests = "".join(" ".join(map(str, (limit, *src))) + "\n" for src, limit, _ in cases)
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../tools/rust/Initial.lean"],
        cwd=ROOT / "lean", input=requests, text=True, stdout=subprocess.PIPE, timeout=120,
    )
    if result.returncode:
        raise ValueError(f"Lean exited with {result.returncode} after {result.stdout[-1000:]}")
    cuts = 0
    successes = 0
    for (src, limit, expected), lean in zip(cases, result.stdout.splitlines(), strict=True):
        rust = read(src, limit)
        if expected is not None and rust != expected:
            raise ValueError(f"budget {limit} for {src!r} gave {rust} instead of {expected}")
        if "|".join(f"{kind} {a} {b}" for kind, a, b in rust) != lean:
            raise ValueError(f"budget {limit} for {src!r} gave Rust {rust} and Lean {lean}")
        if expected is None:
            if rust[-1][0] == "end":
                raise ValueError(f"unexpected success for {src!r} with budget {limit}")
        elif expected[-1][0] == "end":
            successes += 1
        else:
            cuts += 1
    if (len(cases), successes, cuts) != (1669, 360, 1081):
        raise ValueError("incomplete Rust file coverage")
    print(f"Rust and Lean agreed on {len(cases)} budgets, including {successes} successful parses "
          f"and {cuts} cuts of valid files")


if __name__ == "__main__":
    main()
