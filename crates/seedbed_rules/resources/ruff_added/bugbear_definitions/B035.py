{key: 1 for x in y}
{(a, b): 1 for x in y}
{a.b: 1 for x in y}
{x.b: 1 for x in y}
{a[x]: 1 for x in y}
{1 + a: 1 for x in y}
{-a: 1 for x in y}
{a or b: 1 for x in y}
{f(): 1 for x in y}
{n: 1 for x in y if (n := 1)}
{n: 1 for x in [n for n in y]}
{(): 1 for x in y}
{"a": 1 for x in y}
