from cryptography.hazmat.primitives.ciphers import modes

modes.ECB()
mode = modes.ECB(vector)
modes.CBC(vector)
modes.GCM(vector)
