"""Independent enumeration of request covers and exact pair-weight matchings on small instances."""
from itertools import product,combinations
import json,sys
from functools import lru_cache
from pathlib import Path
W=(2,3,5)
def cost(mask,res=0):return sum(w for k,w in enumerate(W) if mask & ~res & (1<<k))
def partitions(ids):
    if not ids:
        yield ();return
    i,*rest=ids
    for p in partitions(rest):yield ((i,),)+p
    for j in rest:
        for p in partitions([e for e in rest if e!=j]):yield ((i,j),)+p
def best(xs,res):
    candidates=[]
    for groups in partitions(list(range(len(xs)))):
        total=sum(cost(xs[g[0]] | xs[g[-1]],res) for g in groups)
        candidates.append((total,groups))
    return min(candidates)
def matching(xs,res):
    @lru_cache(None)
    def credits(ids):
        if not ids:return 0
        i,*tt=ids
        return max([credits(tuple(tt))]+[cost(xs[i]&xs[j],res)+credits(tuple(v for v in tt if v!=j)) for j in tt])
    return sum(cost(v,res) for v in xs)-credits(tuple(range(len(xs))))
def run(path):
    checked=0;witness=None;worst=0
    for xs in product(range(8),repeat=4):
        first=best(xs,0)[1]
        for res in (0,1,2,4):
            val,p=best(xs,res);assert matching(xs,res)==val
            stale=sum(cost(xs[g[0]]|xs[g[-1]],res) for g in first)
            if stale-val>worst:worst=stale-val;witness=dict(requests=xs,resident_mask=res,stale_cost=stale,optimal_cost=val,old_pairs=first,new_pairs=p)
            checked+=1
    assert worst>0
    with path.open('x',encoding='utf8') as f:json.dump(dict(weights=W,contracts=checked,largest_loss=worst,witness=witness),f,indent=2)
if __name__=='__main__':run(Path(sys.argv[1]))
