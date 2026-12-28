import Spec.CheckExamples

namespace Spec.CheckExamples

open Spec

example : verdict "from __future__ import braces\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import nope\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import *\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import annotations, nope\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import braces as b\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import Annotations\n" = some (some .futureFeature) := by decide +kernel
example : verdict "'doc'\nfrom __future__ import nope\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import nope; x = 1\n" = some (some .futureFeature) := by decide +kernel
example : verdict "'doc'\nfrom __future__ import braces\nx = 1\n" = some (some .futureFeature) := by decide +kernel
example : verdict "'a' 'b'\nfrom __future__ import nope\n" = some (some .futureFeature) := by decide +kernel
example : verdict "# c\n'a'\n# d\nfrom __future__ import nope\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import (annotations, nope)\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import nope as annotations\n" = some (some .futureFeature) := by decide +kernel
example : verdict "('x')\nfrom __future__ import nope\n" = some (some .futureFeature) := by decide +kernel
example : verdict "u'd'\nfrom __future__ import nope\n" = some (some .futureFeature) := by decide +kernel
example : verdict "r'd'\nfrom __future__ import nope\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import (\n    annotations,\n    nope,\n)\n" = some (some .futureFeature) := by decide +kernel
example : verdict "'a'\\\n'b'\nfrom __future__ import nope\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import annotations\nfrom __future__ import division, nope, generators\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import annotations;from __future__ import nope\n" = some (some .futureFeature) := by decide +kernel
example : verdict "from __future__ import annotations\n" = some none := by decide +kernel
example : verdict "'doc'\nfrom __future__ import annotations\n" = some none := by decide +kernel
example : verdict "from __future__ import absolute_import, with_statement, print_function\n" = some none := by decide +kernel
example : verdict "from __future__ import (annotations,)\n" = some none := by decide +kernel
example : verdict "from __future__ import annotations\nfrom __future__ import division\n" = some none := by decide +kernel
example : verdict "from ..__future__ import nope\n" = some none := by decide +kernel
example : verdict "from __future__ import annotations\nx = 1\nfrom __future__ import nope\n" = some none := by decide +kernel
example : verdict "x = 1\nfrom __future__ import nope\n" = some none := by decide +kernel
example : verdict "from os import path\nfrom __future__ import nope\n" = some none := by decide +kernel
example : verdict "def f():\n    from __future__ import nope\n" = some none := by decide +kernel
example : verdict "try:\n    from __future__ import nope\nexcept ImportError:\n    pass\n" = some none := by decide +kernel
example : verdict "f'x'\nfrom __future__ import nope\n" = some none := by decide +kernel
example : verdict "'a'\n'b'\nfrom __future__ import nope\n" = some none := by decide +kernel
example : verdict "1\nfrom __future__ import nope\n" = some none := by decide +kernel
example : verdict "'x' + 'y'\nfrom __future__ import nope\n" = some none := by decide +kernel
example : verdict "from __future__ import annotations\n'doc'\nfrom __future__ import nope\n" = some none := by decide +kernel
example : verdict "from __future__ import annotations; x = 1; from __future__ import nope\n" = some none := by decide +kernel
example : verdict "from __future__ import annotations\nif 1: pass\nfrom __future__ import nope\n" = some none := by decide +kernel
example : verdict "from __future__ import annotations\nfrom __future__.x import nope\nfrom __future__ import nope\n" = some none := by decide +kernel
example : verdict "from ... __future__ import nope\n" = some none := by decide +kernel
example : Check.featureNameOk (Lexical.utf8 0xE9) ⟨0, 2⟩ = false := by decide +kernel
example : Check.futureMatches (Lexical.utf8_text "_＿future__") ⟨0, 12⟩ false = true := by
  rw [Lexical.utf8_text, String.toList_ofList]; decide +kernel
example : Check.featureNameOk (Lexical.utf8_text "ｎope") ⟨0, 6⟩ = false := by
  rw [Lexical.utf8_text, String.toList_ofList]; decide +kernel
example : Check.featureNameOk (Lexical.utf8_text "unicode_literaⅼsX") ⟨0, 19⟩ = false := by
  rw [Lexical.utf8_text, String.toList_ofList]; decide +kernel
example : Check.featureNameOk (Lexical.utf8_text "dⅳision") ⟨0, 9⟩ = true := by
  rw [Lexical.utf8_text, String.toList_ofList]; decide +kernel
example : Check.featureNameOk (Lexical.utf8_text "diⅵsion") ⟨0, 9⟩ = true := by
  rw [Lexical.utf8_text, String.toList_ofList]; decide +kernel
example : Check.featureNameOk (Lexical.utf8_text "neﬅed_scopes") ⟨0, 14⟩ = true := by
  rw [Lexical.utf8_text, String.toList_ofList]; decide +kernel
example : Check.featureNameOk (Lexical.utf8_text "generator_ﬆop") ⟨0, 15⟩ = true := by
  rw [Lexical.utf8_text, String.toList_ofList]; decide +kernel

end Spec.CheckExamples
