from app.base import Words as Base
from django.db.models import TextChoices as Choices


class Color(Base):
    RED = "rouge"
    GREEN = "vert"


class Size(Choices):
    BIG = "énorme"
