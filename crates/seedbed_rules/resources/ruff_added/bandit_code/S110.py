import builtins
from builtins import Exception as Error

try:
    pass
except builtins.Exception:
    pass
try:
    pass
except Error:
    pass
try:
    pass
except (ValueError, BaseException):
    pass
try:
    pass
except (ValueError, (Exception,)):
    pass
try:
    pass
except ValueError:
    pass
try:
    pass
except Exception as e:
    ...
try:
    pass
except Exception:
    pass
    pass
try:
    pass
except:
    pass


def f(Exception):
    try:
        pass
    except Exception:
        pass
    while True:
        try:
            pass
        except BaseException:
            continue
        except:
            continue
