import flask
from markupsafe import Markup, escape

Markup(name)
flask.Markup(f"<b>{name}</b>")
Markup("<b>safe</b>")
Markup("<b>" "safe</b>")
escape(name)
