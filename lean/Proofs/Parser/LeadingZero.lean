import Proofs.Lexical.NumberScan
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem number_kind_leading_zero (source : Slice U8) (range : text.TextRange)
    (hlen : range.start.val + 2 ≤ range.«end».val) (hend : range.«end».val ≤ source.length)
    (hzero : source.val[range.start.val]! = 48#u8)
    (hbase : source.val[range.start.val + 1]! ∉ [120#u8, 88#u8, 111#u8, 79#u8, 98#u8, 66#u8])
    (hsuffix : source.val[range.«end».val - 1]! ∉ [106#u8, 74#u8]) :
    action.number_kind source range ⦃ k =>
      k = if (((specSrc source).drop range.start.val).take (range.«end».val - range.start.val)).all
        Proofs.Lexical.Model.zero_or_underscore then .Int else .Float ⦄ := by
  have read (i : Usize) (b : U8) (h : i.val < source.val.length) (hb : b = source.val[i.val]) :
      source.val[i.val]! = b := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, hb]
  unfold action.number_kind
  simp only [show ¬ range.«end» ≤ range.start by scalar_tac,
    show ¬ range.«end» > source.len by scalar_tac, ↓reduceIte]
  step as ⟨i, hi⟩
  step as ⟨last, hlast⟩
  rw [← hi, read i last (by scalar_tac) hlast] at hsuffix
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsuffix
  simp only [hsuffix.1, hsuffix.2, ↓reduceIte]
  step as ⟨n, hn⟩
  simp only [show n ≥ 2#usize by scalar_tac, ↓reduceIte]
  step as ⟨first, hfirst⟩
  rw [read range.start first (by scalar_tac) hfirst] at hzero
  simp only [hzero, ↓reduceIte]
  step as ⟨j, hj⟩
  step as ⟨base, hb⟩
  rw [← hj, read j base (by scalar_tac) hb] at hbase
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hbase
  obtain ⟨nx, nX, no, nO, nb, nB⟩ := hbase
  simp only [nx, nX, no, nO, nb, nB, ↓reduceIte]
  step with lexer.number.only_zeros_eq source range.start range.«end» hend as ⟨z, hz⟩
  rw [← hz]
  split <;> simp

end seedbed_python.parser
