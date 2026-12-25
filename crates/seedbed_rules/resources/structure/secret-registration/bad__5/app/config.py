import os


class Config:
    api_token: str = ""
    other_token: str = ""
    typed_token: str = ""
    either_token: str = ""
    method_token: str = ""

    @classmethod
    def from_env(cls):
        typed: str = os.environ["TYPED_TOKEN"]
        first = os.environ.get("FIRST_TOKEN") or os.environ.get("SECOND_TOKEN")

        return cls(
            api_token=required("API_TOKEN"),
            other_token=required("OTHER_TOKEN").replace("BEARER", ""),
            typed_token=typed.strip(),
            either_token=first,
            method_token=cls.need("METHOD_TOKEN"),
        )

    def secrets(self):
        return [self.api_token, self.other_token, self.typed_token, self.either_token, self.method_token]
