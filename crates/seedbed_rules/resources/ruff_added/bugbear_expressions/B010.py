setattr(x, "__debug__", 1)
setattr(x, "a", 1)
y = setattr(x, "a", 1)
print(setattr(x, "a", 1))
(setattr(x, "a", 1))


quoted: "setattr(x, 'a', 1)"
