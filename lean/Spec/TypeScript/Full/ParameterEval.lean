import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem annotationTarget_strict (strict : ctx.flags.typeProbe = false) :
    eval src call ctx pos annotationTarget = call .type ctx pos := by
  simp [annotationTarget, missingTypeAt, eval, strict]

theorem annotationTarget_probe (probe : ctx.flags.typeProbe = true) :
    eval src call ctx pos annotationTarget =
      match scan src pos .typeDelimiter ctx.mode with
      | .error d => .fail (.lexical d)
      | .ok t =>
        if typeOperandBoundary t.kind then
          let name := Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)
          .hit (Node.reference ctx name none pos) pos {}
        else call .type ctx pos := by
  cases hs : scan src pos .typeDelimiter ctx.mode with
  | error => simp [annotationTarget, missingTypeAt, typeOperandEnd, eval, probe, hs]
  | ok t =>
    cases h : typeOperandBoundary t.kind <;>
      simp [annotationTarget, missingTypeAt, typeOperandEnd, eval, probe, hs, h, Derivation.append]

theorem annotation_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos annotation = .hit value stop tr) :
    ∃ t inner, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .colon ∧
      call .type ctx t.span.stop = .hit value stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.annotation, "colon", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨_, _, inner, ht, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit ht
  rw [eval_cut_hit, annotationTarget_strict strict] at hc
  exact ⟨t, inner, hs, hk, hc, rfl⟩

theorem annotation_miss :
    eval src call ctx pos annotation = .fail .miss ↔
      ∃ t, scan src pos .normal ctx.mode = .ok t ∧ t.kind ≠ .colon := by
  rw [annotation, eval_tag, ite_eq_left (by rfl)]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, tok, hs, markReply]
  | ok t =>
    by_cases hk : t.kind = .colon
    · cases hc : eval src call ctx t.span.stop annotationTarget with
      | fail reason => cases reason <;> simp [eval, tok, hs, hk, hc, markReply]
      | hit => simp [eval, tok, hs, hk, hc, markReply]
    · simp [eval, tok, hs, hk, markReply]

def Node.parameterName? : Node → Option Node
  | .mk _ .parameter (.optionalMany _ fs) _ =>
    match fs with
    | .optional _ (.optional name _) => name
  | _ => none

theorem Node.thisParameter_name (t : Token) (ty : Option Node) :
    (Node.thisParameter ctx t ty stop).parameterName? =
      some (Node.inContext ctx t.span .identifier (.derived .nil)) := rfl

theorem Node.parameter_name (dots : Option Node) (name : Node) (question ty init : Option Node) :
    (Node.parameter ctx dots name question ty init stop).parameterName? = some name := rfl

theorem applyParameterModifiers_name (mods : Items Node) (n : Node) :
    (applyParameterModifiers mods n).parameterName? = n.parameterName? := by
  unfold applyParameterModifiers
  split <;> rfl

theorem Node.thisParameter_children (t : Token) (ty : Option Node) :
    (Node.thisParameter ctx t ty stop).children =
      Node.inContext ctx t.span .identifier (.derived .nil) :: ty.toList := by
  simp [Node.thisParameter, Node.inContext, Node.children, Fields.children]

theorem thisParameter_hit {d : Nat} (strict : ctx.flags.typeProbe = false)
    (hit : run grammar src (d + 2) .this_parameter ctx pos = .hit value stop tr) :
    ∃ t next ty, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwThis ∧
      scan src t.span.stop .normal ctx.mode = .ok next ∧
      value = Node.thisParameter ctx t ty stop ∧ value.flags = .ofContext ctx ∧
      value.children = Node.inContext ctx t.span .identifier (.derived .nil) :: ty.toList ∧
      match ty with
      | none => next.kind ≠ .colon ∧ stop = t.span.stop ∧
          tr = ⟨[t], [⟨.this_parameter, "this", pos, stop⟩]⟩
      | some target => next.kind = .colon ∧ ∃ inner,
          run grammar src d .type ctx next.span.stop = .hit target stop inner ∧
          tr = ⟨t :: next :: inner.tokens, ⟨.this_parameter, "this", pos, stop⟩ ::
            ⟨.annotation, "colon", t.span.stop, stop⟩ :: inner.marks⟩ := by
  change eval src (run grammar src (d + 1)) ctx pos thisParameter = _ at hit
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, ty, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, ht, ha, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit ht
  obtain ⟨_, _, _, ho, he, rfl⟩ := eval_seq_hit.mp ha
  rw [eval_here] at he
  cases he
  cases ty with
  | none =>
    obtain ⟨miss, rfl, rfl⟩ := eval_opt_none.mp ho
    change eval src (run grammar src d) ctx t.span.stop annotation = .fail .miss at miss
    obtain ⟨next, hn, ne⟩ := annotation_miss.mp miss
    exact ⟨t, next, none, hs, hk, hn, rfl, rfl, Node.thisParameter_children t none, ne, rfl, rfl⟩
  | some target =>
    have hc := eval_opt_some.mp ho
    change eval src (run grammar src d) ctx t.span.stop annotation = _ at hc
    obtain ⟨next, inner, hn, eq, body, rfl⟩ := annotation_hit strict hc
    exact ⟨t, next, some target, hs, hk, hn, rfl, rfl, Node.thisParameter_children t _,
      eq, inner, body, by simp [Derivation.append]⟩

private theorem choice_miss {α : Type} (reply : Reply α) :
    choiceReply reply (.fail .miss) = reply := by
  cases reply with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem parameterName_strict (strict : ctx.flags.typeProbe = false) :
    eval src call ctx pos parameterName = call .binding_name ctx pos := by
  rw [parameterName, eval_choice, eval_ref]
  simp [eval, strict, choice_miss]

theorem missingParameterName_result :
    eval src call ctx pos missingParameterName =
      if ctx.flags.typeProbe then
        .hit (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) pos {}
      else .fail .miss := by
  cases h : ctx.flags.typeProbe <;> simp [missingParameterName, eval_mapWithContext, eval, h]

theorem parameterBody_result :
    eval src call ctx pos parameterBody =
      choiceReply (markReply .parameter "this" pos (call .this_parameter ctx pos))
        (eval src call (ctx.enter .parameterBinding) pos bindingParameter) := by
  rw [parameterBody, eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref, eval_within]

theorem applyParameterModifiers_binding (mods : Items Node) (dots : Option Node)
    (name : Node) (question ty init : Option Node) :
    let bare := Node.parameter ctx dots name question ty init stop
    let updated := applyParameterModifiers mods bare
    updated.span = ⟨(mods.values.head?.map (·.span.start)).getD bare.span.start, stop⟩ ∧
      updated.flags = bare.flags ∧ updated.children = mods.values ++ bare.children := by
  refine ⟨rfl, rfl, ?_⟩
  simp [applyParameterModifiers, Node.parameter, Node.children, Node.inContext, Fields.children]

theorem parameter_hit (hit : eval src call ctx pos parameter = .hit value stop tr) :
    (eval src call ctx pos formalModifiers = .fail .miss ∧
      eval src call ctx pos parameterBody = .hit value stop tr) ∨
    ∃ mods t q bare first last,
      eval src call (ctx.enter .parameterModifiers) pos (modifierGroups (r := .parameter)) =
        .hit mods q first ∧
      scan src q .normal ctx.mode = .ok t ∧
      (ctx.flags.typeProbe = false → t.kind ≠ .kwThis) ∧
      eval src call ctx q parameterBody = .hit bare stop last ∧
      value = applyParameterModifiers mods bare ∧
      tr = ⟨first.tokens ++ last.tokens, ⟨.parameter, "modifiers", pos, q⟩ ::
        (first.marks ++ last.marks)⟩ := by
  obtain ⟨⟨front, bare⟩, hv, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨hp, valid⟩ := eval_validate_hit.mp hv
  obtain ⟨q, _, last, hf, hb, rfl⟩ := eval_seq_hit.mp hp
  cases front with
  | none =>
    obtain ⟨miss, rfl, rfl⟩ := eval_opt_none.mp hf
    exact .inl ⟨miss, hb⟩
  | some pair =>
    obtain ⟨mods, t⟩ := pair
    obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp (eval_opt_some.mp hf)
    obtain ⟨_, first, _, hg, ht, rfl⟩ := eval_seq_hit.mp (eval_validate_hit.mp h).1
    obtain ⟨hs, rfl, rfl⟩ := peek_hit_iff.mp ht
    refine .inr ⟨mods, t, _, bare, first, last, hg, hs, ?_, hb, rfl,
      by simp [Derivation.append]⟩
    intro strict
    simpa [modifierIssue, strict] using valid

theorem parameter_this_error {mods : Items Node} {t : Token} {q : Nat} {first : Derivation}
    (strict : ctx.flags.typeProbe = false) (kind : t.kind = .kwThis)
    (front : eval src call ctx pos formalModifiers = .hit (mods, t) q first)
    (body : eval src call ctx q parameterBody = .hit value stop tr) :
    eval src call ctx pos parameter = .fail (.syntaxError mods.span.start) := by
  rw [parameter, eval, eval, eval, eval_opt, front]
  simp [optReply, body, modifierIssue, strict, kind]

theorem parameterHead_hit {d : Nat} {dots : Option Node} {name : Node}
    (strict : ctx.flags.typeProbe = false)
    (hit : eval src (run grammar src (d + 1)) ctx pos parameterHead = .hit (dots, name) stop tr) :
    ∃ t, scan src pos .normal ctx.mode = .ok t ∧
      match dots with
      | none => t.kind ≠ .ellipsis ∧ run grammar src (d + 1) .binding_name ctx pos = .hit name stop tr
      | some node => t.kind = .ellipsis ∧ node = Node.inContext ctx t.span .dotDotDotToken .nil ∧
          ∃ inner, run grammar src (d + 1) .binding_name ctx t.span.stop = .hit name stop inner ∧
            tr = ⟨t :: inner.tokens, ⟨.rest_parameter, "dots", pos, t.span.stop⟩ :: inner.marks⟩ := by
  rw [parameterHead, eval] at hit
  split at hit
  next miss =>
    obtain ⟨_, hn, eq⟩ := eval_map_hit.mp hit
    rw [parameterName_strict strict] at hn
    cases eq
    simp only [eval_map, eval_seq, eval_ref, eval_cut] at miss
    cases hr : run grammar src (d + 1) .rest_parameter ctx pos with
    | fail reason =>
      simp [hr, bindReply] at miss
      subst reason
      change eval src (run grammar src d) ctx pos restParameter = .fail .miss at hr
      rw [restParameter, eval_tag, ite_eq_left (by rfl)] at hr
      cases hs : scan src pos .normal ctx.mode with
      | error => simp [eval, tokenNode, Form.mapWithContext, tok, hs, markReply] at hr
      | ok t =>
        refine ⟨t, rfl, ?_, hn⟩
        intro hk
        simp [eval, tokenNode, Form.mapWithContext, tok, hs, hk, markReply] at hr
    | hit _ q =>
      cases hb : eval src (run grammar src (d + 1)) ctx q requiredBindingName with
      | fail reason => cases reason <;> simp [hr, hb, bindReply, cutReply] at miss
      | hit => simp [hr, hb, bindReply, cutReply] at miss
  · obtain ⟨⟨dots, _⟩, hp, eq⟩ := eval_map_hit.mp hit
    cases eq
    obtain ⟨_, _, _, hr, hc, rfl⟩ := eval_seq_hit.mp hp
    change eval src (run grammar src d) ctx pos restParameter = _ at hr
    obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hr
    obtain ⟨t, ht, rfl⟩ := eval_mapWithContext_hit.mp hm
    obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit ht
    obtain ⟨⟨_, _⟩, hb, rfl⟩ := eval_map_hit.mp (eval_cut_hit.mp hc)
    obtain ⟨_, _, inner, hv, hn, rfl⟩ := eval_seq_hit.mp hb
    obtain ⟨_, rfl, rfl⟩ := peek_hit_iff.mp (eval_validate_hit.mp hv).1
    rw [eval_choice, parameterName_strict strict, missingParameterName_result,
      ite_eq_right (by simp [strict]), choice_miss] at hn
    exact ⟨t, hs, hk, rfl, inner, hn, rfl⟩

theorem parameterQuestion_hit (hit : eval src call ctx pos parameterQuestion = .hit value stop tr) :
    ∃ t, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .question ∧ stop = t.span.stop ∧
      value = Node.inContext ctx t.span .questionToken .nil ∧
      tr = ⟨[t], [⟨.parameter, "optional", pos, stop⟩]⟩ := by
  obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨t, ht, rfl⟩ := eval_mapWithContext_hit.mp h
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit ht
  exact ⟨t, hs, hk, rfl, rfl, rfl⟩

theorem bindingParameter_hit (hit : eval src call ctx pos bindingParameter = .hit value stop tr) :
    ∃ dots name question ty init p q r first optional annotationTrace last,
      eval src call ctx pos parameterHead = .hit (dots, name) p first ∧
      eval src call ctx p (opt parameterQuestion) = .hit question q optional ∧
      optReply q (markReply .parameter "annotation" q (call .annotation ctx q)) = .hit ty r annotationTrace ∧
      optReply r (markReply .parameter "default" r (call .initializer ctx r)) = .hit init stop last ∧
      value = Node.parameter ctx dots name question ty init stop ∧ value.flags = .ofContext ctx ∧
      value.children = dots.toList ++ name :: (question.toList ++ ty.toList ++ init.toList) ∧
      tr = ⟨first.tokens ++ optional.tokens ++ annotationTrace.tokens ++ last.tokens,
        ⟨.parameter, "binding", pos, p⟩ ::
          (first.marks ++ optional.marks ++ annotationTrace.marks ++ last.marks)⟩ := by
  obtain ⟨⟨⟨dots, name⟩, question, ty, init, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨p, _, _, head, ht, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨_, first, hh, rfl⟩ := eval_tag_hit.mp head
  obtain ⟨q, optional, _, hq, ha, rfl⟩ := eval_seq_hit.mp ht
  obtain ⟨r, annotationTrace, _, hty, hi, rfl⟩ := eval_seq_hit.mp ha
  obtain ⟨_, last, _, hf, he, rfl⟩ := eval_seq_hit.mp hi
  rw [eval_here] at he
  cases he
  rw [eval_opt, parameterType, eval_tag, ite_eq_left (by rfl), eval_ref] at hty
  rw [eval_opt, parameterDefaultValue, eval_tag, ite_eq_left (by rfl), eval_ref] at hf
  refine ⟨dots, name, question, ty, init, p, q, r, first, optional, annotationTrace, last,
    hh, hq, hty, hf, rfl, rfl, ?_, by simp [Derivation.append]⟩
  simp [Node.parameter, Node.children, Node.inContext, Fields.children]

theorem stalledParameter_hit {t : Token}
    (hit : eval src call ctx pos stalledParameter = .hit t stop tr) :
    scan src pos .normal ctx.mode = .ok t ∧ (t.kind = .less ∨ t.kind ∈ stalledParameterKinds) ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  unfold stalledParameter at hit
  generalize stalledParameterKinds = ks at *
  induction ks with
  | nil =>
    obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit hit
    exact ⟨hs, .inl hk, rfl, rfl⟩
  | cons k ks ih =>
    rw [List.foldr_cons, eval] at hit
    split at hit
    · obtain ⟨hs, hk, rfl, rfl⟩ := ih hit
      exact ⟨hs, hk.imp_right (List.mem_cons_of_mem k), rfl, rfl⟩
    · obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit hit
      exact ⟨hs, .inr (by simp [hk]), rfl, rfl⟩

theorem missingParameterPrefix_hit (hit : eval src call ctx pos missingParameterPrefix = .hit () stop tr) :
    (∃ mods, eval src call (ctx.enter .parameterModifiers) pos (modifierGroups (r := .parameter_list)) =
      .hit mods stop tr) ∨
    ∃ t, scan src pos .normal ctx.mode = .ok t ∧ t.kind ∈ [.kwConst, .kwDefault, .kwExport, .kwIn] ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  unfold missingParameterPrefix at hit
  dsimp only at hit
  rw [eval] at hit
  split at hit
  · obtain ⟨t, h, _⟩ := eval_map_hit.mp hit
    rw [eval] at h
    split at h
    rw [eval] at h
    split at h
    rw [eval] at h
    split at h
    all_goals
      obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit h
      exact .inr ⟨t, hs, by simp [hk], rfl, rfl⟩
  · obtain ⟨mods, h, _⟩ := eval_map_hit.mp hit
    exact .inl ⟨mods, h⟩

theorem namelessParameterHead_hit (hit : eval src call ctx pos namelessParameterHead = .hit () stop tr) :
    (∃ t, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .question ∧
      stop = t.span.stop ∧ tr = { tokens := [t] }) ∨
    ∃ q question first rest,
      eval src call ctx pos missingParameterPrefix = .hit () q first ∧
      eval src call ctx q (opt (r := .parameter_list) (tok .question)) = .hit question stop rest ∧
      tr = first.append rest := by
  rw [namelessParameterHead, eval] at hit
  split at hit
  · obtain ⟨⟨⟨⟩, question⟩, h, _⟩ := eval_map_hit.mp hit
    obtain ⟨q, first, rest, hp, hq, rfl⟩ := eval_seq_hit.mp h
    exact .inr ⟨q, question, first, rest, hp, hq, rfl⟩
  · obtain ⟨t, h, _⟩ := eval_map_hit.mp hit
    exact .inl ⟨t, normalToken_hit h⟩

theorem probeParameterStep_hit {item : Option Node} {comma : Option Token}
    (hit : eval src call ctx pos probeParameterStep = .hit (item, comma) stop tr) :
    match item with
    | none => call .parameter ctx pos = .fail .miss ∧
        ((∃ t, scan src pos .normal ctx.mode = .ok t ∧
          (t.kind = .less ∨ t.kind ∈ stalledParameterKinds) ∧ comma = none ∧
          stop = t.span.stop ∧ tr = { tokens := [t] }) ∨
        ∃ ty init start p q head first middle last,
          eval src call ctx pos namelessParameterHead = .hit () start head ∧
          optReply start (call .annotation ctx start) = .hit ty p first ∧
          optReply p (call .initializer ctx p) = .hit init q middle ∧
          eval src call ctx q (opt (r := .parameter_list) (tok .comma)) = .hit comma stop last ∧
          tr = head.append (first.append (middle.append last)))
    | some n => ∃ q first last, call .parameter ctx pos = .hit n q first ∧
        eval src call ctx q (opt (r := .parameter_list) (tok .comma)) = .hit comma stop last ∧
        tr = first.append last := by
  rw [probeParameterStep, eval] at hit
  split at hit
  next miss =>
    have skipped : call .parameter ctx pos = .fail .miss := by
      simp only [eval_map, eval_seq, eval_ref, eval_opt] at miss
      cases hc : call .parameter ctx pos with
      | fail reason => simpa [hc, bindReply] using miss
      | hit n q =>
        cases ht : eval src call ctx q (tok (r := .parameter_list) .comma) with
        | fail reason => cases reason <;> simp [hc, ht, bindReply, optReply] at miss
        | hit => simp [hc, ht, bindReply, optReply] at miss
    rw [eval] at hit
    split at hit
    · obtain ⟨t, h, eq⟩ := eval_map_hit.mp hit
      cases eq
      obtain ⟨hs, hk, rfl, rfl⟩ := stalledParameter_hit h
      exact ⟨skipped, .inl ⟨t, hs, hk, rfl, rfl, rfl⟩⟩
    · obtain ⟨⟨⟨⟩, ty, init, _⟩, h, eq⟩ := eval_map_hit.mp hit
      cases eq
      obtain ⟨start, head, _, hh, ha, rfl⟩ := eval_seq_hit.mp h
      obtain ⟨p, first, _, hty, hi, rfl⟩ := eval_seq_hit.mp ha
      obtain ⟨q, middle, last, hinit, hc, rfl⟩ := eval_seq_hit.mp hi
      rw [eval_opt, eval_ref] at hty hinit
      exact ⟨skipped, .inr ⟨ty, init, start, p, q, head, first, middle, last, hh, hty, hinit, hc, rfl⟩⟩
  · obtain ⟨⟨n, sep⟩, h, eq⟩ := eval_map_hit.mp hit
    cases eq
    exact eval_seq_hit.mp h

theorem probeParameterList_strict (strict : ctx.flags.typeProbe = false) :
    eval src call ctx pos probeParameterList = .fail .miss := by
  simp [probeParameterList, eval, strict]

theorem parameterList_hit {args : Delimited} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos parameterList = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ left right inner,
      scan src pos .normal ctx.mode = .ok left ∧ left.kind = .leftParen ∧
      scan src args.items.span.stop .normal ctx.mode = .ok right ∧ right.kind = .rightParen ∧
      args.span = ⟨left.span.start, right.span.stop⟩ ∧ args.items.span.start = left.span.stop ∧
      eval src call ctx left.span.stop (.commaItems (r := .parameter_list) (.ref .parameter) true true) =
        .hit args.items args.items.span.stop inner ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.parameter_list, "parameters", pos, stop⟩ :: inner.marks⟩ := by
  rw [parameterList, eval_tag, eval_choice, probeParameterList_strict strict] at hit
  exact delimitedItems_hit (r := .parameter_list) ⟨"parameters", by decide⟩ (.ref .parameter)
    .leftParen (requiredRight .rightParen) requiredRight_hit (by rwa [eval_tag])

end Spec.TypeScript.Full
