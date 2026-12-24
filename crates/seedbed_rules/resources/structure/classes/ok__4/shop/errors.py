class ShopError(Exception):
    pass


class Gone(ShopError):
    def tell(self) -> None:
        print(self)
