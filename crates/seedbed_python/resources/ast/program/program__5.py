def process(data, handler=None):
    result = []
    for index, item in enumerate(data):
        try:
            value = handler(item) if handler else item
        except (ValueError, KeyError) as error:
            print(error)
            continue
        except Exception:
            raise
        else:
            result.append((index, value))
        finally:
            pass
    while result:
        last = result.pop()
        if last[0] > 3:
            break
        elif last[0] == 2:
            del last
        else:
            global counter
            counter += 1
    with open("f") as f, open("g") as g:
        assert f is not g, "same"
    squares = [n * n for n in range(10) if n % 2]
    mapping = {k: v for k, v in zip("ab", "cd")}
    return squares, mapping, lambda a, *b, c=1, **d: (a, b, c, d)
