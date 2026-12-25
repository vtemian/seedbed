import os


class Config:
    api_token: str = ""
    a_token: str = ""
    b_token: str = ""
    c_token: str = ""
    d_token: str = ""

    @classmethod
    def from_env(cls):
        return cls(
            api_token=os.environ.get("API_TOKEN", ""),
            a_token=os.environ.get("A_TOKEN", ""),
            b_token=os.environ.get("B_TOKEN", ""),
            c_token=os.environ.get("C_TOKEN", ""),
            d_token=os.environ.get("D_TOKEN", ""),
        )

    def secrets(self):
        return [self.api_token, self.a_token, self.b_token, self.c_token, self.d_token]
