import os
from pathlib import Path


class Config:
    api_token: str = ""
    other_token: str = ""

    @classmethod
    def from_env(cls):
        return cls(
            api_token=os.environ.get("API_TOKEN", "").replace("\\n", "\n").split(",")[0],
            other_token=read(Path("keys"), int("5"), os.getenv("OTHER_TOKEN", "none").strip("X")),
        )

    def secrets(self):
        return [self.api_token, self.other_token]
