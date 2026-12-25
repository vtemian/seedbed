def a(row):
    return str(row["name"])


def b(row):
    return int(row.get("age", 0))


class C:
    def d(self):
        return float(self.data.get("é"))


ROWS = str({}["k"])
