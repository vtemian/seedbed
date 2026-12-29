# Seedbed in Rattle

These experiments target x86-64 Linux with AVX2. Use only trusted inputs.
[Rattle](https://github.com/anthropics/rattle) is an unmaintained research preview.
The [threat model](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md)
lists the compiler, checker and machine assumptions.

| Language | Folder |
| --- | --- |
| JavaScript and JSX | [`javascript/`](javascript/README.md) |
| Python | [`python/`](python/README.md) |
| PHP | [`php/`](php/README.md#build) |
| Rust 2024 | [`rust/`](rust/README.md) |
| TypeScript and TSX | [`typescript/`](typescript/README.md) |
| CSS | [`css/`](css/README.md) |

These packages share the Bazel workspace in this folder. Each has its own Makefile,
comparisons and proofs.

## Build

From the repository root, with rustup, GCC and Bazelisk installed as `bazel`,
[bootstrap Rattle](https://github.com/anthropics/rattle/blob/main/rattle/README.md#building-from-source)
once. This takes several hours and needs about 32 GiB of RAM.

```sh
git clone https://github.com/anthropics/rattle.git .tools/rattle
git -C .tools/rattle checkout --detach 3237c1496bb7566637d2bacf51c67d8c984d4e56
(cd .tools/rattle/antt && rustup target add x86_64-unknown-linux-musl)
(cd .tools/rattle/rattle && ./bootstrap.sh)
```

Then follow the build steps for [JavaScript](javascript/README.md#build),
[Python](python/README.md#build) or
[TypeScript](typescript/README.md#reproduce).
See [CSS](css/README.md#build) for the CSS package.
