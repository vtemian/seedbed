from pydantic import BaseModel, field_validator

MAX_NAME = 20

type Names = list[str]


class Receipt(BaseModel):
    name: str

    @field_validator("name")
    @classmethod
    def short(cls, name: str) -> str:
        return name[:MAX_NAME]
