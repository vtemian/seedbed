def total(prices):
    result = sum(prices)
    return result


def report(prices):
    def label(value):
        return f"{value}"

    header = "total"
    amount = total(prices)
    return header + label(amount)


def trace(function):
    print(function)
    print(function)
    return function


@trace
async def fetch(url):
    """Fetch.

    Twice.
    """
    "also text"
    return await url


@app.route("/")
def index():
    return render()


async def serve():
    await fetch("a")
    index()


if __name__ == "__main__":
    serve()
    report([])


class Job:
    def run(self):
        def step():
            raise ValueError

        step()
        step_two = 1
        return step_two


def configure():
    name = "x"
    print(name)


configure(
)


if True:

    def guarded():
        print("guarded")


def main():
    for _ in range(2):
        pass
    guarded()
    print()
