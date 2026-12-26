try:
    from django.utils.safestring import mark_safe
except ImportError:
    from django.utils.html import mark_safe

try:
    from django.utils.safestring import mark_safe as other
except ImportError:
    other = None


@mark_safe
def a():
    pass


@other
def b():
    pass
