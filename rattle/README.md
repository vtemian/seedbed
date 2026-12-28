# Seedbed in Rattle

These experiments target x86-64 Linux with AVX2. Use only trusted inputs.
[Rattle](https://github.com/anthropics/rattle) is an unmaintained research preview.
The [threat model](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md)
lists the compiler, checker and machine assumptions.

| Language | Folder |
| --- | --- |
| Python | [`python/`](python/README.md) |
| PHP | [`php/`](php/README.md) |
| TypeScript and TSX | [`typescript/`](typescript/README.md) |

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

Then follow the build steps for [Python](python/README.md#build) or
[TypeScript](typescript/README.md#reproduce).
The [PHP guide](php/README.md#build) also covers the PHP 8.5.3 comparisons.
