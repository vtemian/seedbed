import yaml
from yaml import load, SafeLoader, cyaml, loader

yaml.load(a)
load(a)
yaml.load(a, Loader=yaml.SafeLoader)
yaml.load(a, SafeLoader)
yaml.load(a, cyaml.CSafeLoader)
yaml.load(a, loader.SafeLoader)
yaml.load(a, yaml.BaseLoader)
yaml.load(a, yaml.Loader)
yaml.load(a, Loader=other)
yaml.load(a, Loader=yaml.SafeLoader())
yaml.load(a, Loader=pick(yaml.Loader))
yaml.load(*a)
yaml.load(a, **kwargs)
yaml.load_all(a)
yaml.safe_load(a)
x: "yaml.load(a)"
