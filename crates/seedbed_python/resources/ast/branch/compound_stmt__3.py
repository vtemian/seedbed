import sys


args = sys.argv
if len(args) > 1:
    name = args[1]
    # greet
    print('hello', name)
else:
    name = None

while name is None:

    name = input()
    if name:
        break
