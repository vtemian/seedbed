import jinja2
import mako.template
from jinja2 import Environment, select_autoescape
from mako import template
from mako.template import Template

Environment()
Environment(autoescape=True)
Environment(autoescape=False)
Environment(autoescape=None)
Environment(autoescape=select_autoescape())
Environment(autoescape=other())
Environment(autoescape=jinja2.select_autoescape())
Environment(autoescape=jinja2.other())
Environment(autoescape=1)
Environment(autoescape=a)
Environment(**kwargs)
jinja2.environment.Environment()
jinja2.sandbox.SandboxedEnvironment()
Template("a")
template.Template("a")
mako.template.Template("a")
mako.lookup.TemplateLookup()
x: "Environment()"
y: list["Template('a')"]
