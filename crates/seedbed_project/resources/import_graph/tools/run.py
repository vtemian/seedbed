import shop
import run_missing
import sqlalchemy
import sqlalchemy_utils


def main():
    from sqlalchemy.orm import Session

    return Session(shop, run_missing, sqlalchemy, sqlalchemy_utils)
