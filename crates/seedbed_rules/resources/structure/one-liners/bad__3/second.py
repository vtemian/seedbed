def key(item):
    return item.id


def ordered(items):
    print(items)
    return sorted(items, key=key)
