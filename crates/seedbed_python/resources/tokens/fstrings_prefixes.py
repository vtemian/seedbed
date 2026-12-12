a = f'x{a}y' + F"x{a}y"
b = fr'\d{a}' + Fr"\d{a}" + fR'{a}' + FR"{a}"
c = rf'\d{a}' + Rf"{a}" + rF'{a}' + RF"{a}"
d = f'' + f"" + f'plain text'
e = f'{a}' f"{b}" 'c' f'''{c}''' f"""{d}"""
