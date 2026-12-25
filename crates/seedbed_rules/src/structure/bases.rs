use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Kind {
    Record,
    Model,
    Choices,
    Framework,
    Exception,
    Protocol,
    Meta,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BaseKind {
    Mixin,
    Only(Kind),
}

pub(crate) fn listed() -> HashMap<&'static str, BaseKind> {
    let tables: [(&[&str], BaseKind); 9] = [
        (ANNOTATED, BaseKind::Only(Kind::Record)),
        (ENUMS, BaseKind::Only(Kind::Record)),
        (SCHEMAS, BaseKind::Only(Kind::Record)),
        (MODELS, BaseKind::Only(Kind::Model)),
        (CHOICES, BaseKind::Only(Kind::Choices)),
        (FRAMEWORKS, BaseKind::Only(Kind::Framework)),
        (EXCEPTIONS, BaseKind::Only(Kind::Exception)),
        (PROTOCOLS, BaseKind::Only(Kind::Protocol)),
        (MIXINS, BaseKind::Mixin),
    ];
    let mut found = HashMap::new();
    for (names, kind) in tables {
        found.extend(names.iter().map(|name| (*name, kind)));
    }
    found
}

pub(crate) fn makes_a_record(decorator: &str) -> bool {
    DATACLASSES.contains(&decorator)
}

const ENUMS: &[&str] = &[
    "enum.Enum",
    "enum.Flag",
    "enum.IntEnum",
    "enum.IntFlag",
    "enum.StrEnum",
];

pub(crate) const SCHEMAS: &[&str] = &[
    "pydantic.BaseModel",
    "pydantic.BaseSettings",
    "pydantic.RootModel",
    "pydantic_settings.BaseSettings",
    "sqlalchemy.orm.DeclarativeBase",
    "sqlalchemy.orm.MappedAsDataclass",
    "sqlmodel.SQLModel",
];

pub(crate) const ANNOTATED: &[&str] = &[
    "typing.NamedTuple",
    "typing.TypedDict",
    "typing_extensions.NamedTuple",
    "typing_extensions.TypedDict",
];

pub(crate) const MODELS: &[&str] = &[
    "django.contrib.auth.base_user.AbstractBaseUser",
    "django.contrib.auth.forms.UserChangeForm",
    "django.contrib.auth.models.AbstractBaseUser",
    "django.contrib.auth.models.AbstractUser",
    "django.contrib.gis.db.models.Model",
    "django.db.models.Model",
    "django.db.models.base.Model",
    "django.forms.ModelForm",
    "django.forms.models.ModelForm",
    "rest_framework.serializers.BaseSerializer",
    "rest_framework.serializers.HyperlinkedModelSerializer",
    "rest_framework.serializers.ListSerializer",
    "rest_framework.serializers.ModelSerializer",
    "rest_framework.serializers.Serializer",
];

pub(crate) const CHOICES: &[&str] = &[
    "django.db.models.Choices",
    "django.db.models.IntegerChoices",
    "django.db.models.TextChoices",
    "django.db.models.enums.Choices",
    "django.db.models.enums.IntegerChoices",
    "django.db.models.enums.TextChoices",
];

pub(crate) const FRAMEWORKS: &[&str] = &[
    "allauth.account.adapter.DefaultAccountAdapter",
    "allauth.account.forms.RequestLoginCodeForm",
    "allauth.account.forms.SignupForm",
    "allauth.account.views.ConfirmLoginCodeView",
    "allauth.account.views.LoginView",
    "allauth.account.views.RequestLoginCodeView",
    "allauth.account.views.SignupView",
    "allauth.socialaccount.forms.SignupForm",
    "argparse.Action",
    "django.apps.AppConfig",
    "django.contrib.admin.EmptyFieldListFilter",
    "django.contrib.admin.ModelAdmin",
    "django.contrib.admin.SimpleListFilter",
    "django.contrib.admin.StackedInline",
    "django.contrib.admin.TabularInline",
    "django.contrib.admin.apps.AdminConfig",
    "django.contrib.auth.admin.UserAdmin",
    "django.contrib.sitemaps.Sitemap",
    "django.contrib.staticfiles.testing.StaticLiveServerTestCase",
    "django.core.mail.backends.base.BaseEmailBackend",
    "django.core.management.base.BaseCommand",
    "django.db.migrations.Migration",
    "django.db.models.Field",
    "django.db.models.Manager",
    "django.db.models.QuerySet",
    "django.forms.EmailField",
    "django.forms.Field",
    "django.forms.Form",
    "django.test.LiveServerTestCase",
    "django.test.SimpleTestCase",
    "django.test.TestCase",
    "django.test.TransactionTestCase",
    "django.utils.deprecation.MiddlewareMixin",
    "django.views.View",
    "django.views.generic.CreateView",
    "django.views.generic.DeleteView",
    "django.views.generic.DetailView",
    "django.views.generic.FormView",
    "django.views.generic.ListView",
    "django.views.generic.TemplateView",
    "django.views.generic.UpdateView",
    "django.views.generic.View",
    "gunicorn.glogging.Logger",
    "health_check.backends.BaseHealthCheckBackend",
    "health_check.views.MainView",
    "html.parser.HTMLParser",
    "http.server.BaseHTTPRequestHandler",
    "http.server.ThreadingHTTPServer",
    "httpx.SyncByteStream",
    "json.JSONDecoder",
    "json.JSONEncoder",
    "json.decoder.JSONDecoder",
    "json.encoder.JSONEncoder",
    "logging.Filter",
    "logging.Formatter",
    "logging.Handler",
    "logging.Logger",
    "logging.StreamHandler",
    "logging.handlers.WatchedFileHandler",
    "storages.backends.s3boto3.S3Boto3Storage",
    "unittest.IsolatedAsyncioTestCase",
    "unittest.TestCase",
    "unittest.case.TestCase",
    "urllib.request.HTTPRedirectHandler",
    "whitenoise.storage.CompressedManifestStaticFilesStorage",
];

const EXCEPTIONS: &[&str] = &[
    "builtins.ArithmeticError",
    "builtins.AssertionError",
    "builtins.AttributeError",
    "builtins.BaseException",
    "builtins.BaseExceptionGroup",
    "builtins.BlockingIOError",
    "builtins.BrokenPipeError",
    "builtins.BufferError",
    "builtins.BytesWarning",
    "builtins.ChildProcessError",
    "builtins.ConnectionAbortedError",
    "builtins.ConnectionError",
    "builtins.ConnectionRefusedError",
    "builtins.ConnectionResetError",
    "builtins.DeprecationWarning",
    "builtins.EOFError",
    "builtins.EncodingWarning",
    "builtins.EnvironmentError",
    "builtins.Exception",
    "builtins.ExceptionGroup",
    "builtins.FileExistsError",
    "builtins.FileNotFoundError",
    "builtins.FloatingPointError",
    "builtins.FutureWarning",
    "builtins.GeneratorExit",
    "builtins.IOError",
    "builtins.ImportError",
    "builtins.ImportWarning",
    "builtins.IndentationError",
    "builtins.IndexError",
    "builtins.InterruptedError",
    "builtins.IsADirectoryError",
    "builtins.KeyError",
    "builtins.KeyboardInterrupt",
    "builtins.LookupError",
    "builtins.MemoryError",
    "builtins.ModuleNotFoundError",
    "builtins.NameError",
    "builtins.NotADirectoryError",
    "builtins.NotImplementedError",
    "builtins.OSError",
    "builtins.OverflowError",
    "builtins.PendingDeprecationWarning",
    "builtins.PermissionError",
    "builtins.ProcessLookupError",
    "builtins.PythonFinalizationError",
    "builtins.RecursionError",
    "builtins.ReferenceError",
    "builtins.ResourceWarning",
    "builtins.RuntimeError",
    "builtins.RuntimeWarning",
    "builtins.StopAsyncIteration",
    "builtins.StopIteration",
    "builtins.SyntaxError",
    "builtins.SyntaxWarning",
    "builtins.SystemError",
    "builtins.SystemExit",
    "builtins.TabError",
    "builtins.TimeoutError",
    "builtins.TypeError",
    "builtins.UnboundLocalError",
    "builtins.UnicodeDecodeError",
    "builtins.UnicodeEncodeError",
    "builtins.UnicodeError",
    "builtins.UnicodeTranslateError",
    "builtins.UnicodeWarning",
    "builtins.UserWarning",
    "builtins.ValueError",
    "builtins.Warning",
    "builtins.WindowsError",
    "builtins.ZeroDivisionError",
    "subprocess.CalledProcessError",
];

pub(crate) const PROTOCOLS: &[&str] = &["typing.Protocol", "typing_extensions.Protocol"];

const MIXINS: &[&str] = &[
    "_typing.Generic",
    "builtins.int",
    "builtins.object",
    "builtins.str",
    "typing.Generic",
    "typing_extensions.Generic",
];

pub(crate) const DATACLASSES: &[&str] =
    &["dataclasses.dataclass", "pydantic.dataclasses.dataclass"];

pub(crate) const ATTRS_CLASSES: &[&str] = &[
    "attr.attrs",
    "attr.define",
    "attr.s",
    "attrs.define",
    "attrs.frozen",
];
