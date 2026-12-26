key in (obj.keys())
(key) in obj.keys()
((a, b)) not in obj.keys()
x = [k for k in obj.keys()]
x = f((k in obj.keys()))
for (k) in obj.keys():
    pass
for ((k, v)) in obj.keys():
    pass
foo(k) in obj.keys()
(a or b) in obj.keys()

quoted: "key in obj.keys()"
grouped: "(key) in obj.keys()"
looped: "[key for key in obj.keys()]"
