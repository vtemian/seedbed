SENTENCE = "a,b"
TWICE = "a"
TWICE = "b"


class Holder:
    text = "a,b"
    typed: str
    number = 1

    class Deeper:
        text = "x"

    def method(self):
        self.text.split(",")[0]


SENTENCE.split(",")[0]
SENTENCE.split(",")[-1]
SENTENCE.rsplit(",")[0]
SENTENCE.rsplit(",")[-0]
SENTENCE.rsplit(",")[-0x1]
SENTENCE.split(",")[1]
SENTENCE.split(",")[-2]
SENTENCE.split(",")[True]
SENTENCE.split(",", 1)[0]
SENTENCE.split(maxsplit=1)[0]
SENTENCE.split(**{"maxsplit": 1})[0]
SENTENCE.split(**options)[0]
SENTENCE.split(*parts)[0]
TWICE.split(",")[0]
"a,b".split(",")[0]
b"a,b".split(b",")[0]
f"a,{SENTENCE}".split(",")[0]
SENTENCE.split("(")[0].split("[")[0]
SENTENCE.split("(")[1][2].rsplit("[")[-1]
SENTENCE.upper().split(",")[0]
Holder.text.split(",")[0]
Holder.typed.split(",")[0]
Holder.number.split(",")[0]
Holder.Deeper.text.split(",")[0]
unknown.split(",")[0]
annotated: "SENTENCE.split(',')[0]"
quoted: "Literal[SENTENCE.split(',')[0]]"


def parameters(one: str, two, *three: str, four: "str" = ""):
    one.split()[0]
    two.split()[0]
    three.split()[0]
    four.split()[0]


def returns() -> str:
    pass


returns.split()[0]
(walrus := str(1)).strip()
walrus.split()[0]
with str() as entered:
    entered.split()[0]
