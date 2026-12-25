from app.features.shop import views


def load(request, limit):
    return views.total([limit])


PICKED = views.total
