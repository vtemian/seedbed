import pickle


def later(a):
    eval(a)
    pickle.loads(a)
    eval = 1
    pickle = 1
    eval(a)
    pickle.loads(a)


eval(1)
del eval
eval(1)
