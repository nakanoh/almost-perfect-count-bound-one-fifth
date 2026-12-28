"""Direct divisor sieve and independent checks on the even case."""
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
from math import gcd,prod
import json,sys

def need(ok):
    if not ok: raise ValueError('invalid almost-perfect calculation')

def primes(n):
    for i in range(2,n+1):
        if n%i==0:
            yield i
            while n%i==0:n//=i
        if n==1:break

def compute():
    t=F(1,5)
    a=3*t/4
    need(5*t==1 and F(1,2)-2*a==t and t<F(1,4))
    # The contribution has H exponent -3/2 + 1.
    N=200000
    s=[0]*(N+1)
    for j in range(1,N+1):
        for i in range(j,N+1,j):s[i]+=j
    ap=[i for i in range(1,N+1) if s[i]+1==2*i]
    need(ap==[2**k for k in range(N.bit_length())])
    stats=Counter()
    for H in ap:
        for u in range(1,80,2):
            Y=H*u*u
            if Y>N:break
            M=s[Y]
            need(M==(2*H-1)*s[u*u] and M%2)
            stats['parts']+=1
            if M<=5000 and gcd(2*Y,M)==1:
                R=sum((2*Y*i*i-1)%M==0 for i in range(M))
                need(R<=2**len(list(primes(M))))
                stats['unit_classes']+=R
                stats['moduli']+=1
            for p in (3,5,7,11,13,17,19,23):
                n=Y*p*p
                if n>N or u%p==0:continue
                need(2*n-1-s[n]==(2*Y-M)*p*p-M*p-(M+1))
                stats['last_prime_identities']+=1
    return dict(previous='1/4',bound=str(t),threshold=str(a),H_power=str(1-F(3,2)),
        limit=N,solutions=ap,cases=dict(stats))

def distinct(items):
    obj=dict(items)
    need(len(obj)==len(items))
    return obj

def check(data,model):
    need(json.dumps(data,sort_keys=True)==json.dumps(model,sort_keys=True))

if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')
    model=compute()
    check(json.loads(path.read_text(encoding='utf8'),object_pairs_hook=distinct),model)
    print('PASS',model)
