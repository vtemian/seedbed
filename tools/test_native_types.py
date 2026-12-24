import unittest

import native_types as native

NODE = "def tree.NodeId := Std.U32\n\n"


def row(name, signature):
    return {"kind": "data", "lean": "seedbed_python." + name, "name": name.split(".")[-1], "sig": signature}


class ProjectionTests(unittest.TestCase):
    def test_alias_and_nested_containers(self):
        lean = NODE + """structure tree.Paths where
  start : Std.U32
  optional : alloc.vec.Vec (Option tree.NodeId)
  «open» : Bool
"""
        data = row("tree.Paths", """pub record Paths : Type 0 where
  pub start : UScalar UScalarTy-U32-con
  pub optional : Vec (Option (UScalar UScalarTy-U32-con))
  pub open' : Bool""")
        out = native.projections(lean, [data])
        self.assertIn("start = UScalar-val {ty = UScalarTy-U32-con} x.start", out)
        self.assertIn("optional (λ item. tree-NodeId item)", out)
        self.assertIn("«open» = x.open'", out)
        with self.assertRaisesRegex(ValueError, "field mismatch"):
            native.projections(lean.replace("start", "end"), [data])
        with self.assertRaisesRegex(ValueError, "node ID"):
            native.projections(lean.replace("Std.U32", "Std.U8"), [data])

    def test_single_variant_translated_as_record(self):
        lean = NODE + """inductive tree.One where
| One : Std.U32 → tree.NodeId → tree.One
"""
        data = row("tree.One", """pub record One : Type 0 where
  pub a : UScalar UScalarTy-U32-con
  pub a' : UScalar UScalarTy-U32-con""")
        out = native.projections(lean, [data])
        self.assertIn("rt.tree-One.One (UScalar-val {ty = UScalarTy-U32-con} x.a) (tree-NodeId x.a')", out)

    def test_variant_and_inventory_checks(self):
        lean = NODE + """inductive token.Kind where
| EndOfFile : token.Kind
| Name : token.Kind
"""
        data = row("token.Kind", """pub data Kind : Type 0 where
  Kind-end_of_file-con : Kind
  Kind-name-con : Kind""")
        out = native.projections(lean, [data])
        self.assertIn("model.Kind-end_of_file-con = rt.token-Kind.EndOfFile", out)
        self.assertIn("model.Kind-name-con = rt.token-Kind.Name", out)
        for src, records in [
            (lean, []),
            (NODE, [data]),
            (lean, [data, data]),
            (lean.replace("Name", "Other"), [data]),
            (lean.replace("| Name : token.Kind", ""), [data]),
            (lean.replace("Name :", "Name : unknown.Data →"), [data]),
        ]:
            with self.subTest(src=src, records=records), self.assertRaises(ValueError):
                native.projections(src, records)


if __name__ == "__main__":
    unittest.main()
