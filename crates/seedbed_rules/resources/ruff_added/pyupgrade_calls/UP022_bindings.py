import subprocess
from subprocess import PIPE


def later(a):
    subprocess.run(a, check=True, universal_newlines=True, stdout=PIPE, stderr=PIPE)
    subprocess = 1
    subprocess.run(a, check=True, universal_newlines=True, stdout=PIPE, stderr=PIPE)


def pipe(a):
    subprocess.run(a, check=True, stdout=PIPE, stderr=PIPE)
    PIPE = 1
