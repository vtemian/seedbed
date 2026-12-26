from .expatreader import create_parser


def parse(source):
    return make_parser()


def make_parser():
    return create_parser()


parse("a")
