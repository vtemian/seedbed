#!/bin/bash
# Rebuild the training executable in a disposable copy of the pinned compiler.
# Only the two sets of counters on stdout go into a release build.
set -euo pipefail
export LC_ALL=C
: "${RUN_UNDER:?set RUN_UNDER to a sandbox for the training compiler and programs}"
read -ra sandbox <<< "$RUN_UNDER"
package=$(dirname "$(realpath "$0")")
checkout=$(realpath "$1")
tools=$(realpath "$2")
table=${3:-$checkout/rattle/build/compiler/backend/abi/tables/listings/src/lib.rt}
table=$(realpath "$table")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
git -C "$checkout" archive 3237c1496bb7566637d2bacf51c67d8c984d4e56 \
    'rattle/compiler/**/src/*.rt' 'rattle/compiler/**/BUILD.bazel' \
    'rattle/library/**/src/*.rt' 'rattle/library/**/BUILD.bazel' 'rattle/third_party/**/*.rt' \
    rattle/compiler/cli/source-hash/quote.sh rattle/bootstrap/steps.sh rattle/bazel/rust.bzl \
    rattle/bazel/hash_sources.sh rattle/tools/profile/counting.patch | tar --strip-components=1 -xf -
patch -p1 --silent <tools/profile/counting.patch

# Feed the first pass's hot calls to the standalone MIR compiler on pass two.
# This copy and the training binaries have no role in checking proofs.
sed -i '
    /^use crate::front;/i use std::sync::Arc;\nuse profile::Profile;
    /^    let program = Program {/i\
    if let Ok(text) = std::fs::read_to_string("calls") {\
        let profile = Arc::new(Profile::parse(&text));\
        for w in workers.iter_mut() {\
            w.follow(Arc::clone(&profile));\
        }\
    }
' compiler/cli/verified/src/back.rt
mkdir -p compiler/{cli/source-hash,backend/abi/tables/listings}/src
cp "$table" compiler/backend/abi/tables/listings/src/lib.rt
bash bazel/hash_sources.sh $(find compiler -path '*/src/*.rt' -type f) |
    bash compiler/cli/source-hash/quote.sh >compiler/cli/source-hash/src/lib.rt

# Use Rattle's own ordering of the compiler and library crates.
source bootstrap/steps.sh
arguments() {
    local crate tag dep arg
    for crate in $(crates "$1"); do
        tag=$(name "$crate")
        if [[ $1 == compiler/* && $crate == library/* ]]; then
            echo "$tag=$tools/library/$tag/$tag.rti"
            continue
        fi
        arg="$tag=$(root "$crate")"
        for dep in $(dependencies "$crate"); do
            arg+=",$(name "$dep")"
        done
        if [[ $tag == verified ]]; then arg+=,profile; fi
        echo "$arg"
    done
}
mapfile -t compiler < <(arguments compiler/cli/verified)
mapfile -t library < <(arguments library/std)
"$tools/rattle" build --unproved --threads 1 --crate-name verified --output counting \
    -O3 "${compiler[@]}" >&2
mkdir base
cp compiler/base/src/counts.rt base/
echo 'pub mod counts;' >base/lib.rt
cp -R "$package/../typescript/src" typescript
cp -R "$package/src" javascript
cp "$package/train.rt" .
cp "$package/../typescript/node_modules/typescript/lib/_tsc.js" learn.js
echo 'e8f349eabd48486bdb2bf9dc1a00c89d58297270c54b745838879e2859194419  learn.js' | sha256sum --quiet -c -
tar chf train.src --hard-dereference --format=ustar --owner=0 --group=0 --mtime="@0" \
    $(find library -path '*/src/*.rt' | sort) base typescript javascript train.rt
"${sandbox[@]}" ./counting mir --library-crates core,os,access,global,alloc,heap,std --threads 1 \
    "${library[@]}" base=base/lib.rt,core,std seedbed_typescript=typescript/lib.rt,core,std \
    seedbed_javascript=javascript/lib.rt,core,seedbed_typescript,std \
    train=train.rt,core,base,seedbed_javascript,std <train.src >train.mir
for stage in first second; do
    "${sandbox[@]}" ./counting compile --threads 1 --unproved -O3 <train.mir >"$stage"
    chmod u+x "$stage"
    "${sandbox[@]}" ./"$stage" >"$stage.txt"
    grep -qx 'total 711445' "$stage.txt"
    if [[ $stage == first ]]; then grep '^c ' first.txt >calls; fi
done
grep -q ' seedbed_typescript::' second.txt
cat calls
grep '^f ' second.txt
