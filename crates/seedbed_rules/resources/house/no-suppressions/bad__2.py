# mypy: ignore-errors
# pylint: disable=all
# pyright: basic
# isort: skip_file
x = [1,2]  # fmt: skip
def f(  # reason # noqa: E501
    a,
):
    return a  #	Type: Ignore
