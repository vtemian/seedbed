import Spec.CheckExamples

namespace Spec.CheckExamples

open Spec

example : verdict "'\\x'\n" = some (some .escape) := by decide +kernel
example : verdict "'\\xz'\n" = some (some .escape) := by decide +kernel
example : verdict "'\\x4'\n" = some (some .escape) := by decide +kernel
example : verdict "'\\U00110000'\n" = some (some .escape) := by decide +kernel
example : verdict "'\\Uffffffff'\n" = some (some .escape) := by decide +kernel
example : verdict "'\\U0001F60'\n" = some (some .escape) := by decide +kernel
example : verdict "'\\N{DIGIT ONE'\n" = some (some .escape) := by decide +kernel
example : verdict "'\\N'\n" = some (some .escape) := by decide +kernel
example : verdict "'''\\x'''\n" = some (some .escape) := by decide +kernel
example : verdict "'a' '\\x'\n" = some (some .escape) := by decide +kernel
example : verdict "b'\\x'\n" = some (some .escape) := by decide +kernel
example : verdict "b'\\xg'\n" = some (some .escape) := by decide +kernel
example : verdict "f'{x}\\x'\n" = some (some .escape) := by decide +kernel
example : verdict "t'\\x'\n" = some (some .escape) := by decide +kernel
example : verdict "f'\\N{DIGIT ONE'\n" = some (some .escape) := by decide +kernel
example : verdict "f'\\N{}'\n" = some (some .escape) := by decide +kernel
example : verdict "'\\x4\\n'\n" = some (some .escape) := by decide +kernel
example : verdict "f'''{x}\\x'''\n" = some (some .escape) := by decide +kernel
example : verdict "'\\x41'\n" = some none := by decide +kernel
example : verdict "b'\\x41'\n" = some none := by decide +kernel
example : verdict "'\\U0001F600'\n" = some none := by decide +kernel
example : verdict "'\\U0010FFFF'\n" = some none := by decide +kernel
example : verdict "rb'\\x'\n" = some none := by decide +kernel
example : verdict "br'\\x'\n" = some none := by decide +kernel
example : verdict "'\\\\x'\n" = some none := by decide +kernel
example : verdict "'\\d'\n" = some none := by decide +kernel
example : verdict "f'\\N{DIGIT ONE}'\n" = some none := by decide +kernel
example : verdict "f'\\N{DIGIT ONE}{x}\\x41'\n" = some none := by decide +kernel
example : verdict "b'\\u12'\n" = some none := by decide +kernel
example : verdict "b'\\U12'\n" = some none := by decide +kernel
example : verdict "'\\777'\n" = some none := by decide +kernel
example : verdict "'\\8'\n" = some none := by decide +kernel
example : verdict "f'{x:\\x41}'\n" = some none := by decide +kernel
example : verdict "f'{x}\\\\x'\n" = some none := by decide +kernel
example : verdict "fr'{x:\\x}'\n" = some none := by decide +kernel
example : verdict "'''a\n\\x41\n'''\n" = some none := by decide +kernel
example : verdict "f'{f\"\\x41\"}\\x42'\n" = some none := by decide +kernel
example : verdict "rf'{f\"\\x41\"}'\n" = some none := by decide +kernel
example : verdict "f'{x!r}\\x41'\n" = some none := by decide +kernel
example : verdict "t'\\x41{x}'\n" = some none := by decide +kernel

end Spec.CheckExamples
