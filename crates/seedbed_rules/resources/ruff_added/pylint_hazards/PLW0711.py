try:
    pass
except (ValueError or TypeError):
    pass
except not ValueError:
    pass
except (ValueError or TypeError, KeyError):
    pass
