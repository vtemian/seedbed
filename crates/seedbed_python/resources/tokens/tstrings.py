a = t'x{a}y' + T"x{a}y"
b = tr'\d{a}' + Tr"{a}" + rt'{a}' + RT"{a}" + Rt'{a}' + tR"{a}"
c = t'{{}}' + t'{x!r:>{w}}' + t'{x=}'
d = t'{f"{x}"}' + f'{t"{x}"}'
e = t'''a
{b}
c'''
