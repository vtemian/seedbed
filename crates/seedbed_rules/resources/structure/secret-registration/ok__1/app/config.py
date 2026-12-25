from os import environ


class Config:
    port: int = 0
    admin_token: str = ""
    database_url: str = ""
    legacy_token: str = ""

    @classmethod
    def from_env(cls):
        url = environ.get("DATABASE_URL", "")

        return cls(
            port=int(environ.get("PORT") or 1),
            admin_token=environ.get("ADMIN_TOKEN", ""),
            database_url=url.strip(),
            legacy_token=environ.get("LEGACY_TOKEN", ""),
        )

    def secrets(self):
        return [self.admin_token, *split(self.database_url), self.legacy_token]
