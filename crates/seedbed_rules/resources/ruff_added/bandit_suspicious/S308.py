from django.utils.html import mark_safe

mark_safe("a")
mark_safe("a" "b")
mark_safe("a", value)
mark_safe(f"a")
mark_safe(b"a")
mark_safe(s="a")
mark_safe("a", flag=1)
mark_safe(*value)
mark_safe()


@mark_safe
def a():
    pass


@ mark_safe
async def b():
    pass


@mark_safe
class C:
    pass


@mark_safe()
def d():
    pass
