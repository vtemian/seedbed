import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.TypeAtomExamples

private def keyword (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 4 .keyword_type (.root .ts) 0

private def parse (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 32 .type
    ⟨.tsx, { awaitContext := true, yieldContext := true, ambient := true }⟩ 0

private def dotted (word : String) : Bool :=
  match keyword word, keyword (word ++ " /*a*/ .X") with
  | .hit n q tr, .fail .miss => q == word.length && n.span == ⟨0, q⟩ &&
      tr.marks.contains ⟨.keyword_type, word, 0, q⟩
  | _, _ => false

example : ["any", "unknown", "string", "number", "bigint", "symbol", "boolean", "undefined",
    "never", "object"].all dotted := by decide +kernel
example : (match keyword "void.X" with
    | .hit n 4 _ => n.kind == .voidKeyword
    | _ => false) = true := by decide +kernel
example : (match keyword "n\\u0075mber.X" with | .fail .miss => true | _ => false) = true := by
  decide +kernel

example : (match parse "(this)" with
    | .hit n 6 tr => n.preorder.map Node.kind == [.parenthesizedType, .thisType] &&
      n.preorder.all (fun child => child.flags == { ambient := true }) &&
      tr.marks.contains ⟨.this_type, "this", 1, 5⟩
    | _ => false) = true := by decide +kernel
example : (match parse "-1n" with
    | .hit n 3 tr => n.preorder.map Node.kind == [.literalType, .prefixUnaryExpression, .bigIntLiteral] &&
      tr.marks.contains ⟨.literal_type, "negative_bigint", 0, 3⟩
    | _ => false) = true := by decide +kernel

example : (match parse " | A & B | C" with
    | .hit (.mk span .unionType (.many types .nil) _) 12 tr =>
      span == ⟨1, 12⟩ && types.span == ⟨0, 12⟩ && !types.trailingComma &&
      types.values.map Node.kind == [.intersectionType, .typeReference] &&
      tr.marks.contains ⟨.union_type, "leading", 0, 8⟩ &&
      tr.marks.contains ⟨.intersection_type, "more", 4, 8⟩ &&
      tr.marks.contains ⟨.union_type, "more", 8, 12⟩
    | _ => false) = true := by decide +kernel

example : (match parse "|&A" with
    | .hit n 3 _ => n.preorder.map Node.kind ==
      [.unionType, .intersectionType, .typeReference, .identifier]
    | _ => false) = true := by decide +kernel

example : (match parse "A extends B ? C : D extends E ? F : G" with
    | .hit n 37 tr =>
      n.children.map Node.kind == [.typeReference, .typeReference, .typeReference, .conditionalType] &&
      n.children.map Node.span == [⟨0, 1⟩, ⟨10, 11⟩, ⟨14, 15⟩, ⟨18, 37⟩] &&
      tr.marks.filter (fun m => m.rule == .conditional_type && m.label == "extends") ==
        [⟨.conditional_type, "extends", 1, 37⟩, ⟨.conditional_type, "extends", 19, 37⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "A extends keyof B | C ? X : Y" with
    | .hit n 29 _ =>
      (n.preorder.filter (·.flags.disallowConditionalTypes)).map Node.kind == [.unionType, .typeOperator]
    | _ => false) = true := by decide +kernel

example : (match parse "A/*\n*/extends B ? C : D" with
    | .hit n 1 tr => n.kind == .typeReference && tr.tokens.map Token.kind == [.identifier]
    | _ => false) = true := by decide +kernel

example : (match parse "infer U extends A ? X : Y" with
    | .hit n 25 tr =>
      n.children.map Node.kind == [.inferType, .typeReference, .typeReference, .typeReference] &&
      tr.marks.filter (fun m => m.rule == .infer_type) == [⟨.infer_type, "parameter", 0, 7⟩] &&
      tr.marks.contains ⟨.conditional_type, "extends", 7, 25⟩
    | _ => false) = true := by decide +kernel

example : (match parse "T extends infer U extends A ? U : never" with
    | .hit n 39 tr =>
      (n.preorder.filter (·.flags.disallowConditionalTypes)).map Node.kind ==
        [.inferType, .typeParameter, .identifier] &&
      tr.marks.filter (fun m => m.rule == .infer_type) ==
        [⟨.infer_type, "parameter", 9, 17⟩, ⟨.infer_type, "constraint", 17, 27⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "infer U\nextends A ? X : Y" with
    | .hit n 7 tr => n.kind == .inferType && tr.tokens.map Token.kind == [.kwInfer, .identifier]
    | _ => false) = true := by decide +kernel

example : (match parse "this\nis T" with
    | .hit n 4 tr => n.kind == .thisType && tr.tokens.map Token.kind == [.kwThis]
    | _ => false) = true := by decide +kernel

example : (match parse "asserts this\nis T" with
    | .hit n 17 tr =>
      n.children.map Node.kind == [.assertsKeyword, .thisType, .typeReference] &&
      tr.marks.filter (fun m => m.rule == .asserts_predicate) ==
        [⟨.asserts_predicate, "this", 0, 12⟩, ⟨.asserts_predicate, "is", 12, 17⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "[T?, ...U?,]" with
    | .hit (.mk _ .tupleType (.many items .nil) _) 12 tr =>
      items.span == ⟨1, 11⟩ && items.trailingComma &&
      items.values.map Node.kind == [.optionalType, .restType] &&
      (items.values.flatMap Node.children).map Node.kind == [.typeReference, .jSDocNullableType] &&
      tr.marks.filter (fun m => m.rule == .optional_type) ==
        [⟨.optional_type, "type", 1, 3⟩, ⟨.optional_type, "question", 3, 3⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "[...x?:T?]" with
    | .hit n 10 tr =>
      n.preorder.map Node.kind == [.tupleType, .namedTupleMember, .dotDotDotToken, .identifier,
        .questionToken, .optionalType, .typeReference, .identifier] &&
      tr.marks.filter (fun m => m.rule == .named_tuple_member) ==
        [⟨.named_tuple_member, "rest", 1, 4⟩, ⟨.named_tuple_member, "optional", 4, 9⟩] &&
      tr.tokens.map Token.kind == [.leftBracket, .ellipsis, .identifier, .question, .colon,
        .identifier, .question, .rightBracket]
    | _ => false) = true := by decide +kernel

example : (match parse "A[][T][]" with
    | .hit n 8 tr =>
      n.preorder.map Node.kind == [.arrayType, .indexedAccessType, .arrayType, .typeReference,
        .identifier, .typeReference, .identifier] &&
      tr.marks.filter (fun m => m.rule == .postfix_type) ==
        [⟨.postfix_type, "primary", 0, 1⟩, ⟨.postfix_type, "array", 1, 3⟩,
         ⟨.postfix_type, "indexed", 3, 6⟩, ⟨.postfix_type, "primary", 4, 5⟩,
         ⟨.postfix_type, "array", 6, 8⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "A[]/*\n*/[T]" with
    | .hit n 3 tr => n.kind == .arrayType && tr.tokens.length == 3
    | _ => false) = true := by decide +kernel

example : (match parse "T![]?" with
    | .hit (.mk span .jSDocNullableType (.child inner (.flag true .nil)) _) 5 tr =>
      span == ⟨0, 5⟩ && inner.preorder.map Node.kind ==
        [.arrayType, .jSDocNonNullableType, .typeReference, .identifier] &&
      tr.marks.filter (fun m => m.rule == .postfix_type) ==
        [⟨.postfix_type, "primary", 0, 1⟩, ⟨.postfix_type, "non_nullable", 1, 2⟩,
         ⟨.postfix_type, "array", 2, 4⟩, ⟨.postfix_type, "nullable", 4, 5⟩]
    | _ => false) = true := by decide +kernel

example : ["T? []", "T? !", "T? | B", "T? -1", "T?\n(X)", "T??x", "T!=x", "T\n!", "T/*\n*/?"].all
    (fun text => match parse text with
      | .hit n 1 tr => n.kind == .typeReference && tr.tokens.map Token.kind == [.identifier]
      | _ => false) := by decide +kernel

example : (match parse "T? -x" with
    | .hit n 2 tr => n.kind == .jSDocNullableType && tr.tokens.map Token.kind == [.identifier, .question]
    | _ => false) = true := by decide +kernel

example : (match parse "*=1", parse "?=1" with
    | .hit a 1 ta, .hit u 1 tu =>
      a.kind == .jSDocAllType && u.kind == .jSDocUnknownType &&
      ta.marks.contains ⟨.jsdoc_all_type, "star", 0, 1⟩ &&
      tu.marks.contains ⟨.jsdoc_question_type, "unknown", 0, 1⟩
    | _, _ => false) = true := by decide +kernel

example : (match parse "??T" with
    | .hit (.mk _ .jSDocNullableType (.child inner (.flag false .nil)) _) 3 tr =>
      inner.kind == .jSDocNullableType && inner.span == ⟨1, 3⟩ &&
      tr.tokens.map (fun t => (t.kind, t.goal)) ==
        [(.question, .typeDelimiter), (.question, .typeDelimiter), (.identifier, .normal)]
    | _ => false) = true := by decide +kernel

example : (match parse "?T[]", parse "!T[]" with
    | .hit a 4 _, .hit b 4 _ =>
      (a.preorder.map Node.kind).take 2 == [.jSDocNullableType, .arrayType] &&
      (b.preorder.map Node.kind).take 2 == [.arrayType, .jSDocNonNullableType]
    | _, _ => false) = true := by decide +kernel

example : (match parse "keyof readonly unique symbol[]" with
    | .hit n 30 tr =>
      n.preorder.map Node.kind == [.typeOperator, .typeOperator, .typeOperator, .arrayType, .symbolKeyword] &&
      n.preorder.map Node.span == [⟨0, 30⟩, ⟨6, 30⟩, ⟨15, 30⟩, ⟨22, 30⟩, ⟨22, 28⟩] &&
      tr.marks.filter (fun m => m.rule == .type_operator) ==
        [⟨.type_operator, "keyof", 0, 30⟩, ⟨.type_operator, "readonly", 5, 30⟩,
         ⟨.type_operator, "unique", 14, 30⟩, ⟨.type_operator, "postfix", 21, 30⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "keyof A[B][] & C" with
    | .hit n 16 _ => (n.preorder.map Node.kind).take 4 ==
        [.intersectionType, .typeOperator, .arrayType, .indexedAccessType]
    | _ => false) = true := by decide +kernel

example : (match parse "typeof A.B<>" with
    | .hit (.mk span .typeQuery (.child name (.optionalMany (some args) .nil)) _) 12 tr =>
      span == ⟨0, 12⟩ && name.kind == .qualifiedName && name.span == ⟨7, 10⟩ &&
      args.span == ⟨11, 11⟩ && args.values.isEmpty &&
      tr.marks.filter (fun m => m.rule == .type_query) ==
        [⟨.type_query, "name", 0, 10⟩, ⟨.type_query, "arguments", 10, 12⟩]
    | _ => false) = true := by decide +kernel

example : ["typeof A\n<T>", "typeof A << y"].all (fun text =>
    match parse text with
    | .hit (.mk _ .typeQuery (.child _ (.optionalMany none .nil)) _) 8 tr =>
      tr.tokens.map Token.kind == [.kwTypeof, .identifier]
    | _ => false) := by decide +kernel

example : (match Initial.run grammar (Initial.ascii "typeof import('x')") 8 .type_query
    (.root .ts) 0 with | .fail .miss => true | _ => false) = true := by decide +kernel

private def errorAt (text : String) (pos : Nat) : Bool :=
  match parse text with
  | .fail (.syntaxError p) => p == pos
  | _ => false

example : errorAt "  n\\u0075mber" 2 := by decide +kernel
example : errorAt "+1" 0 := by decide +kernel
example : errorAt "A & | B" 4 := by decide +kernel
example : errorAt "A | B | " 7 := by decide +kernel
example : errorAt "A[(+1)]" 2 := by decide +kernel
example : errorAt "A[T  " 5 := by decide +kernel
example : errorAt "readonly u\\u006Eique symbol" 9 := by decide +kernel
example : errorAt "keyof /*a*/ .X" 12 := by decide +kernel
example : errorAt "typeof /*x*/ .X" 13 := by decide +kernel
example : errorAt "A[?]" 3 := by decide +kernel
example : errorAt "??=x" 0 := by decide +kernel
example : errorAt "A extends B ? : C" 14 := by decide +kernel
example : errorAt "A extends B extends C ? T : U" 12 := by decide +kernel

end Spec.TypeScript.Full.TypeAtomExamples
