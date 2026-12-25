import sqlalchemy as sa
from sqlalchemy.types import TypeDecorator


class Money(TypeDecorator):
    impl = sa.Integer
    cache_ok = True

    def process_bind_param(self, value, dialect):
        return value, dialect

    def process_result_value(self, value, dialect):
        return value, dialect


class Cents(Money):
    cache_ok = False


class Text(sa.TypeDecorator):
    impl = sa.String


print(Cents, Text)
