import httpx
import psycopg
from sqlalchemy import create_engine
from sqlalchemy.orm import Session


async def connect(url):
    httpx.get(url)
    httpx.Client()
    create_engine(url)
    Session()
    psycopg.connect(url)
