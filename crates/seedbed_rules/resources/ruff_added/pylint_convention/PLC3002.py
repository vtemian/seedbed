(lambda: 1)()
((lambda x: x))(1)
y = (lambda: (lambda: 1)())()
[lambda: 1][0]()
(lambda: 1).__call__()
quoted: "Literal[(lambda: 1)()]"
