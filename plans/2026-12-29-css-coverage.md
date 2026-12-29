# CSS verification coverage

See the [scope and checkpoints](2026-12-29-css-syntax.md) for the edition,
byte policy, recovery decisions and later grammar layers.

| Operation | Lean specification | Rust | Proof | Tests |
| --- | --- | --- | --- | --- |
| Input | `Spec.CSS.Input` | Open | `readScalar_none`, `readScalar_progress` | Lean examples for BOM, newlines, NUL, malformed bytes and UTF-8 |
| Token stream | `Spec.CSS.Stream` | Open | `Trace.total`, `unique`, `exact_iff`, `final_eof`, `length_bound`, `lossless` | Empty and BOM traces |
| Token selection and recovery | Open | Open | Open | Open |
| Components, rules and declarations | Open | Open | Open | Open |
| Flat and recursive tree token projections and byte reconstruction | Open | Open | Open | Open |
| Whole-file construction and structural checking | Open | Open | Open | Open |

`Trace` requires each non-EOF token to equal the scanner result at the
previous boundary and to advance within the source. Its totality theorem
requires a proof of progress at every live byte. The concrete CSS scanner
and its Rust correspondence are still open. No result here establishes
agreement with external parsers or validates a selector or property.

Differential tests, corpus counts and throughput and memory results are
pending. Record divergences and resource limits with the relevant operation.
