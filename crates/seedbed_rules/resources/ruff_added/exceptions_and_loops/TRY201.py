def nested_handlers():
    try:
        run()
    except E as error:
        try:
            raise error
        except F:
            raise error
        else:
            raise error
        finally:
            if error:
                raise error
