a = "\d \\d \\\d" + 'x\q' + b"\N{x}\u1234\z" + u"\_"
b = rb"\d" + Rb'\d' + f"\d{a}\{a}" + rf"\d{a}" + f"{a:\d}"
c = """
\p \
\é""" + "\8\9\1"
d: "list['\d']" = 1
match a:
    case "\s":
        pass
e = f"{{\m}}"
