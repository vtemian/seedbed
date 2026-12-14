for a in b:
    with open(a) as f, open(a) as g:
        for line in f:
            if line:
                try:
                    data = [c for c in line if c]
                except* ValueError as eg:
                    raise
                finally:
                    pass
            else:
                break
else:
    pass
