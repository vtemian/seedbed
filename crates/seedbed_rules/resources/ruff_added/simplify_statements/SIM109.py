if a == b or a == c or d == e or d == f or a == g.h:
    pass
if a == b or a == c:  # note
    pass
x = (a == b
     # note
     or a == c)

quoted: "a == b or a == c"
