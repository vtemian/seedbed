from typing import NamedTuple

from _typing import Generic
from json.decoder import JSONDecoder
from json.encoder import JSONEncoder


class Pair(NamedTuple, Generic):
    left: int


class Encoder(JSONEncoder):
    def default(self, value: object) -> str:
        return str(value)


class Decoder(JSONDecoder):
    def decode(self, text: str) -> str:
        return text
