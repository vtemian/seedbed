import pysnmp.hlapi
from pysnmp.hlapi import CommunityData, UsmUserData
from pysnmp.hlapi.v3arch.asyncio import CommunityData as C, UsmUserData as U

CommunityData("a", mpModel=0)
CommunityData("a", mpModel=1)
CommunityData("a", mpModel=2)
CommunityData("a", mpModel=0x1)
CommunityData("a", mpModel=True)
CommunityData("a", 0)
C("a", mpModel=0)
pysnmp.hlapi.CommunityData(mpModel=0)
pysnmp.CommunityData(mpModel=0)
UsmUserData()
UsmUserData("a", "b")
UsmUserData("a", "b", "c")
UsmUserData("a", authKey="b", privKey="c")
UsmUserData("a", **b)
UsmUserData(*a)
U("a")
x: "UsmUserData('a')"
