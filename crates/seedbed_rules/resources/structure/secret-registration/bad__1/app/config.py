import os
from dataclasses import dataclass, field


@dataclass
class Config:
    name: str = ""
    admin_token: str = ""
    database_url: str = ""
    signing_secret: str = field(default="", repr=False)
    api_keys: str = ""
    db_password: str = ""
    private_key_path: str = ""
    apikey: str = ""
    code_pepper: str = ""
    token_timeout: int = 0
    broker_database_url: str = ""

    @classmethod
    def from_env(cls, env=None):
        environ = os.environ if env is None else env
        signing = environ.get("SIGNING_SECRET", "")

        return cls(
            name=environ.get("NAME", ""),
            admin_token=environ.get("ADMIN_TOKEN", "").replace("\\n", "\n"),
            database_url=environ["DATABASE_URL"],
            signing_secret=signing,
            api_keys=os.getenv("API_KEYS"),
            db_password=environ.get("DB_PASSWORD", ""),
            private_key_path=read(environ, "KEY_PATH", None),
            apikey="literal",
            code_pepper=environ.get("CODE_PEPPER", ""),
            broker_database_url=environ.get("BROKER_DATABASE_URL", ""),
        )

    def secrets(self):
        return [self.admin_token, self.database_url, self.signing_secret, self.db_password, self.private_key_path]
