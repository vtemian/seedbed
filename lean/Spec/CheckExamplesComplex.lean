import Spec.CheckExamples

namespace Spec.CheckExamples

open Spec

example : verdict "match x:\n    case 1 + 2:\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case -1 + 2:\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case (1 + 2):\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case 1 - 2e3:\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case 2j - 1j:\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case -1j + 2j:\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case [[1 + 2]]:\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case (1 + 2, 3):\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case C(1 + 2j, a=3 + 4):\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case 1 + 2 | 3:\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case {1 + 2: x}:\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case {1j + 1j: 1}:\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case [1 + 2j, 3 + 4]:\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case C(a=[1 + 2]):\n        pass\n" = some (some .complexPart) := by decide +kernel
example : verdict "def f():\n    match x:\n        case 1 + 2:\n            pass\n    \n" = some (some .complexPart) := by decide +kernel
example : verdict "try:\n    pass\nexcept E:\n    match x:\n        case 1 + 2:\n            pass\n    \n" = some (some .complexPart) := by decide +kernel
example : verdict "while 1:\n    pass\nelse:\n    match x:\n        case 1 + 2:\n            pass\n    \n" = some (some .complexPart) := by decide +kernel
example : verdict "async def f():\n    async with a:\n        match x:\n            case 1 + 2:\n                pass\n        \n" = some (some .complexPart) := by decide +kernel
example : verdict "try:\n    pass\nexcept* E:\n    match x:\n        case 1 + 2:\n            pass\n    \n" = some (some .complexPart) := by decide +kernel
example : verdict "class C:\n    match x:\n        case {1 + 2: x}:\n            pass\n    \n" = some (some .complexPart) := by decide +kernel
example : verdict "match x:\n    case 1 + 2j:\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case -1 - 2j:\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case 0x10 + 1j:\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case -1.5e3 + 1_0j:\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case -1j:\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case (1+2j):\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case [1 + 2j]:\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case 1 + 2j | 3:\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case {-1 - 2j: x, 2: y}:\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case 1 + 2J:\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case [1 + 2j, 3 - 4j]:\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case C(1 + 2j, a=3 - 4j):\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case -1:\n        pass\n" = some none := by decide +kernel
example : verdict "match x:\n    case 'a':\n        pass\n" = some none := by decide +kernel
example : verdict "if 1:\n    match x:\n        case 1 + 2j:\n            pass\n    \n" = some none := by decide +kernel
example : verdict "class C:\n    match x:\n        case 1 + 2j:\n            pass\n    \n" = some none := by decide +kernel

end Spec.CheckExamples
