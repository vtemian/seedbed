import re


def check_proof(name, source):
    if name == "CheckComplexSem":
        return (
            source.replace("| .matchMapping keys", "| .rawMatchMapping keys")
            .replace("keys.any", "keys.toList.any")
            .replace(
                "Spec.Check.complexBadList src ns",
                "Spec.Check.complexBadList src (Spec.NodeList.ofList ns)",
            )
        )
    if name == "CheckFutureDoc":
        return source.replace(
            "cases n <;> first | rfl | exact absurd rfl (h _ _ _ _)",
            "cases n <;> try rfl\n  rename_i m ns l sp\n"
            "  exact absurd (by simp [Spec.Node.importFrom]) (h m ns l sp)",
        )
    if name == "CheckFuture":
        return source.replace(
            "unfold Spec.futureFeature Spec.Check.futureBad FutureQ\n  rw [hi]",
            "simp only [Spec.futureFeature, Spec.Check.futureBad, FutureQ, "
            "Spec.NodeList.decode_encode, hi]",
        )
    if name == "CheckComplexPat":
        return source.replace(
            "· obtain ⟨nd', ks, ps, rr, hn', hk'⟩ := bwd_mm hm",
            "· rename_i keys patterns rest sp\n"
            "    rw [← Spec.NodeList.encode_decode keys, "
            "← Spec.NodeList.encode_decode patterns] at hm\n"
            "    obtain ⟨nd', ks, ps, rr, hn', hk'⟩ := bwd_mm hm",
        )
    return source


def strings(name, source):
    if name == "SingleString":
        return source.replace(
            "hk, string_action, literal, Spec.Res.outcome]", "hk, literal, Spec.Res.outcome]\n  rfl"
        ).replace(
            "hn, string_action, strings_actions, Spec.concatenateStrings, Spec.altNodes,\n"
            "    Spec.isJoined, literal, Spec.Res.outcome]",
            "hn, literal, Spec.Res.outcome]\n  rfl",
        )
    if name == "StringsLoop":
        return source.replace(
            "[.ref .fstring, .ref .string] 0 e",
            "(Spec.PegList.ofList [.ref .fstring, .ref .string]) 0 e",
        )
    if name == "FstringStart":
        return source.replace("| .ext ", "| .rawExt ").replace(
            "means_start_ext nm vs hk", "means_start_ext nm vs (by simpa [Spec.Node.ext] using hk)"
        )
    if name in ("StringConcat", "StringJoined", "StringPartContent", "TstringConcat"):
        source = source.replace("| ext k ch sp =>", "| rawExt k ch sp =>")
        source = re.sub(
            r"absurd rfl \((h(?:o?2)?) ch sp\)",
            r"absurd (by simp [Spec.Node.ext]) (\1 ch sp)",
            source,
        )
        impossible = "contradiction | " if name in ("StringJoined", "StringPartContent") else ""
        source = re.sub(
            r"· simp \[Spec\.(nodeValues|partItems|templatePartItems|isJoined)\]",
            r"· unfold Spec.\1; split <;> first | rfl | "
            + impossible
            + r"(rename_i heq; exact absurd (Spec.Node.rawExt.inj heq).1 hk)",
            source,
            count=1,
        )
        return source.replace(
            "[hw, hn, Spec.nodeValues]", "[hw, hn, Spec.nodeValues, Spec.NodeList.decode_encode]"
        ).replace("[hn, Spec.partItems]", "[hn, Spec.partItems, Spec.NodeList.decode_encode]")
    if name in ("FstringWhole", "TstringWhole"):
        return source.replace("stringAction]", "stringAction, Spec.PTreeList.decode_encode]")
    return source


def rewrite(module, source):
    name = module.rsplit(".", 1)[-1]
    if module.startswith("Proofs.Check"):
        return check_proof(name, source)
    if not module.startswith("Proofs.Parser."):
        return source
    if name == "KwLoop":
        return source.replace(
            "Spec.Res.ok.injEq,\n          Spec.PTree.seq.injEq", "Spec.Res.ok.injEq"
        )
    if name == "SliceRange":
        return source.replace(
            "simp only [sliceActionZero, optNode_opt, hsc]",
            "rw [sliceActionZero, optNode_opt, optNode_opt, hsc]",
        )
    if name == "AttrBase":
        return (
            source.replace(
                ",\n    action_noa_pass]", "]\n  exact action_noa_pass src toks p q (.node v)"
            )
            .replace(
                ",\n    action_noa_name, hk]", ", hk]\n  exact action_noa_name src toks p (p + 1) p"
            )
            .replace("(ks.map Spec.Peg.tok) cut", "(Spec.PegList.ofList (ks.map Spec.Peg.tok)) cut")
        )
    if name == "DelCtxInv":
        return re.sub(
            r"· simp \[grammar_action, Spec.spineAction,\n"
            r"        Spec.delTAtomAction, DelV, DelOk\.(tuple|list)\]",
            r"· simp [grammar_action, Spec.spineAction, Spec.delTAtomAction, DelV]\n"
            r"      exact DelOk.\1 [] _ (by simp)",
            source,
        )
    if name in ("DefinitionClassTail", "DefinitionFunctionBase", "DefinitionClassAux"):
        source = re.sub(
            r"\| \.(classDef|functionDef|asyncFunctionDef) ",
            lambda match: "| .raw" + match[1][0].upper() + match[1][1:] + " ",
            source,
        )
        source = source.replace("cases isA <;> rfl", "cases isA <;> simp [decF, fnNode]")
        helper = "decF" if name == "DefinitionFunctionBase" else "decOf"
        source = source.replace("⟨rfl, fun ds => rfl⟩", f"⟨by simp [{helper}], fun ds => rfl⟩")
        return source.replace("simp only [decOf]", "simp [decOf]")
    if name == "PatCaptureInv":
        return source.replace("Spec.Res.outcome, pt_action]", "Spec.Res.outcome]").replace(
            "h.2.symm, h.1.symm⟩",
            "h.2.symm, Spec.Value.node.inj (h.1.symm.trans (pt_action src toks p (p + 1) p))⟩",
        )
    if name == "PatKeywordNames":
        return source.replace(
            "simp only [Spec.itemsPatternAction,",
            "simp only [Spec.itemsPatternAction, Spec.PTreeList.decode_encode,",
        )
    return strings(name, source)
