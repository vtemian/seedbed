k = t"0.0.0.0{x}"
l = t"{'0.0.0.0'}"
m = t"/tmp"
n = f"{t'0.0.0.0'}"

match x:
    case "0.0.0.0":
        pass
    case {"/tmp": _}:
        pass

try:
    pass
except* Exception:
    pass
type Alias = "/tmp/alias"
