import flask
from markupsafe import Markup, escape

Markup(name)
flask.Markup(f"<b>{name}</b>")
Markup("<b>safe</b>")
Markup("<b>" "safe</b>")
escape(name)
Markup()
Markup(name, extra)
Markup(name, encoding="a")
Markup(object=name)
Markup(*name)
Markup(b"a")
Markup(escape(name))
x: "Markup(name)"
