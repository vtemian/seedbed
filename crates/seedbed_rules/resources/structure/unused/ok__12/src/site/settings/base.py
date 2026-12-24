__all__ = ["INSTALLED_APPS", "AUTH", "FORMS", "LOGGING"]

INSTALLED_APPS = ["site.apps.SiteConfig"]
AUTH = "site.auth.Backend"
FORMS = {"login": AUTH, "signup": "site.auth.make_form"}
LOGGING = {"filters": {"quiet": {"()": "site.Quiet"}}}
