value = "x"


def before():
    from django.db.models.expressions import RawSQL

    RawSQL(value, [])
    RawSQL("x", [])
    RawSQL(sql="x")
    RawSQL(sql=value)
    RawSQL(f"x")
    RawSQL(b"x")
    RawSQL()
    RawSQL(*value)
