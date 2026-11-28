"""Observables for existing M279 exact rooted subdivided-double-star model."""
from math import gcd,isqrt
from tools_m279 import gtc

def v2(x):return (x&-x).bit_length()-1
NAMES=['m','a_parity','b_parity','gcd_ab','gcd_am','gcd_bm','prime_m','gap_mod3','gap_mod5','gap_mod7','a_mod3','a_mod5','b_mod3','b_mod5','v2_a','v2_b','v2_m','gcd_gap_m','root_zero']

def dataset(n=100):
    if type(n) is not int or not 1<=n<=150:raise ValueError('n')
    cache={m:gtc.possible_counts(m) for m in range(4,2*n+3)}
    rows=[];params=[]
    for a in range(1,n+1):
        for b in range(a,n+1):
            m=a+b+2;gap=b-a;p=cache[m];root=int(a in p or b in p)
            rows.append([m,a%2,b%2,gcd(a,b),gcd(a,m),gcd(b,m),int(all(m%d for d in range(2,isqrt(m)+1))),gap%3,gap%5,gap%7,a%3,a%5,b%3,b%5,v2(a),v2(b),v2(m),gcd(gap,m),root]);params.append([a,b])
    return {'features':NAMES[:],'rows':rows,'target':'root_zero'},params
