"""Small residual quotients for orbit patching. Last k coordinates of G form I."""
from pathlib import Path
import itertools as it
import numpy as np
import json, sys

INPUTS={
    'q5c': (['2014424100','4411211010','1141443001'],['0000000000'],5),
    'q5d': (['322032210','434421401'], '000000000 104203200 420024200 143420200 004121000 403431300 133201400 203140200 112313400'.split(),4),
}
def load(tag):
    G,S,R=INPUTS[tag]
    return (np.array([list(map(int,s)) for s in G]),np.array([list(map(int,s)) for s in S]),R,8)
def words(vs):
    return [''.join(map(str,v)) for v in vs]

def sphere(H, R):
    r = len(H)
    B = np.zeros((5,)*r, dtype=bool)
    B[(0,)*r] = True
    for _ in range(R):
        C = B.copy()
        for col in H.T:
            for i in range(1,5):
                C |= np.roll(B, (i*col)%5, axis=tuple(range(r)))
        B = C
    return B

