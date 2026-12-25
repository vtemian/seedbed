import json


def main(path):
    if path:
        print([loaded(part) for part in path])


def loaded(path):
    text = read(path)
    data = decoded(text)
    return data


def read(path):
    try:
        path.touch()
        return path.read_text()
    except OSError as error:
        path.report(error)
        raise


def decoded(text):
    value = parsed(text)
    value.pop("comment")
    return value


def parsed(text):
    try:
        return json.loads(text)
    except* ValueError:
        raise


def walk(node):
    def visit(child):
        return node.join(child)

    step(node, visit)


def step(node, visit):
    node.open()
    made = maker(node, visit)
    node.close(made)


def maker(node, visit):
    def make(child):
        if child.empty:
            return None
        return visit(child)

    return make


class Tree:
    def grow(self):
        return seed(self)


def seed(tree):
    tree.water()
    return sprout(tree)


def sprout(tree):
    tree.wait()
    return tree.leaf


def outer(tree):
    tree.cut()
    return middle(tree)


def middle(tree):
    tree.dry()
    return inner(tree)


def inner(tree):
    tree.burn()
    return innermost(tree)


def innermost(tree):
    tree.ash()
    return tree.dust


def again(tree):
    return tree.first


def again(tree):
    tree.dig()
    return tree.second


def digger(tree):
    tree.map()
    return again(tree)


def digging(tree):
    tree.fence()
    return digger(tree)


try:
    from fast import packed
except ImportError:
    json = None


def pack(tree):
    packing(tree)
    tree.close()


def packing(tree):
    tree.open()
    packed(tree)


def packed(tree):
    tree.fold()
    tree.tie()
