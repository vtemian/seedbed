model_config = {}


class Row:
    width: int
    model_fields_set = {}

    def area(self):
        model_config = {}
        return self["width"]


print(Row.area)
