from sqlalchemy.types import TypeDecorator


class Plain:
    impl = 1
    cache_ok = True

    def process_bind_param(self):
        return 1


class Money(TypeDecorator):
    precision = 2


print(Plain, Money)
