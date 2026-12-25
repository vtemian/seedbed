class Box:
    def open(self):
        self._lid = 1
        self._lid += 1

    @classmethod
    def build(cls):
        cls._made: int = 1
