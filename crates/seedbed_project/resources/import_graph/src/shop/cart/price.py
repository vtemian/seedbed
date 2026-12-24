import json

from ..stock.level import count


def total(items):
    from shop import mail

    return mail.send(json.dumps(count(items)))
