def run(post, kind):
    if post.kind == "text":
        return 1
    if kind != "image" or "VIDEO" in post.tags:
        return 2
    match kind:
        case "text" | "image":
            return 3
    Post.objects.filter(kind="text")
    Post.objects.filter(kind__in=["image"])
    Post.objects.exclude(kind__exact="VIDEO")
    return kind in ("text",)
