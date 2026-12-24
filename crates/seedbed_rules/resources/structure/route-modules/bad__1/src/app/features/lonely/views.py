from app.features.shop.views import show as shown


async def show(request):
    return await shown(request)
