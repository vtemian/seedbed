for item in {1, 2, 3}:
    pass

for item in {1}:
    pass

for item in {1, 1.0, True}:
    pass

for item in {1, 0x1}:
    pass

for item in {"a", "a"}:
    pass

for item in {"ab", "a" "b"}:
    pass

for item in {b"a", "a", None, ..., 1j, 2.5}:
    pass

for item in {-1, 2}:
    pass

for item in {f"a", "b"}:
    pass

for item in {name, 2}:
    pass

for item in ({"x", "y"}):
    pass


async def later():
    async for item in {1, 2}:
        pass


[item for item in {1, 2}]
{item for item in {1, 2}}
{item: 1 for item in {1, 2}}
sum(item for item in {1, 2})
[a for b in [1] for a in {3, 4}]
quoted: "Literal[[x for x in {5, 6}]]"
for item in {1, True}:
    pass

for item in {0.0, 0j}:
    pass

for item in {1.5, 1.5j, 2, 2.5, 1e300, 18446744073709551616}:
    pass
