import factory
from registry import Base


class UserFactory(factory.Factory):
    class Meta:
        model = dict
        first: int = 1


class Plain(Base):
    class Meta:
        second, third = 1, 2

        class Inner:
            fourth: int

        def fifth(self, sixth):
            return 1


class Settings:
    model_config = {}


print(UserFactory, Plain, Settings)
