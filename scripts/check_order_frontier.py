"""Exhaustively compare the chain formula with arbitrary Boolean rectangles on small orders."""
from itertools import product
from math import comb

def best(n,k):
    needs=[(1<<(j+1))-1 for j in range(n)];opt=n*n
    for row in product(range(1,1<<k),repeat=n):
        unions={sum(1<<i for i,a in enumerate(row) if a&b) for b in range(1<<k)}
        cost=sum(min((u^v).bit_count() for u in unions if u&v==v) for v in needs)
        opt=min(opt,cost)
    return opt

if __name__=="__main__":
    checked=0
    for n in range(2,5):
        for k in range(1,n):
            q,t=divmod(n,k)
            assert best(n,k)==(k-t)*comb(q,2)+t*comb(q+1,2)
            checked+=1
    print(checked,"globally optimal chain cases")
