from logs import Handler


class Mail(Handler):
    def emit(self):
        return 1

    def setUp(self):
        return 2


print(Mail)
