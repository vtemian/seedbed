def outer(rows):
    if rows:
        def inner(row):
            if row:
                for part in row:
                    print(part)
        return inner


class Table:
    async def rows(self):
        while self:
            if self.done:
                return


def factory():
    class Local:
        def method(self):
            with self:
                with self.lock:
                    print(self)
    return Local
