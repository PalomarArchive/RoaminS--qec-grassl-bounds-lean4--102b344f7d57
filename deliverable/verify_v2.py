"""Copyright 2026 Romain Kocupyr. Apache-2.0. Python 3.10+, standard library."""
from pathlib import Path
import math, json, csv, re, hashlib, sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
def demand(test,msg):
    if not test: raise ValueError(msg)
def unique(pairs):
    demand(len(pairs)==len(dict(pairs)),'duplicate key')
    return dict(pairs)
def shifts(a,n):
    # Compute H_l by repeated U_3. Apply the forward triangular recurrence with -4.
    v=a+[0]*(n+1-len(a))
    h=[v[-1]]
    for r in range(n):
        for j in range(n-r):
            v[j]+=3*v[j+1]
        h.append(v[n-r-1])
    v=h[::-1]
    result=[v[0]]
    for r in range(n):
        for j in range(n-r):
            v[j]-=4*v[j+1]
        result.append(v[0])
    return result
def binomial(a,n):
    # (1+3z)^(n-i)(1-z)^i = sum_l binom(i,l)(-4z)^l(1+3z)^(n-l)
    b=[(-4)**l * sum(math.comb(n-l,j-l)*3**(j-l)*a[j] for j in range(l,len(a))) for l in range(len(a))]
    return [sum(math.comb(i,l)*b[l] for l in range(min(i+1,len(b)))) for i in range(n+1)]
def check(row):
    demand(type(row) is dict and set(row)==set("n k d C Y L".split()),"schema")
    n,k,d,L=(row[x] for x in ('n','k','d','L'))
    demand(all(type(x) is int for x in (n,k,d,L)) and 1<=k<=n<=256 and 1<=d<=n and L>0,'parameters')
    C,Y=row['C'],row['Y']
    for a in (C,Y):
        demand(type(a) is list and 0<len(a)<=n+1 and all(type(x) is int and 0<=x<=L for x in a),'coefficient')
    demand(len(C)==d and C[0]>0,'support')
    f,g=binomial(C,n),binomial(Y,n)
    demand(shifts(C,n)==f and shifts(Y,n)==g,'transform mismatch')
    r=[f[i]-(-1)**i*g[i]-(C[i]<<(n-k) if i<d else 0) for i in range(n+1)]
    demand(len(r)==n+1 and min(r)>0,'nonpositive residual')
    return n,k,d
def rejected(row):
    try: check(row)
    except ValueError: return
    raise RuntimeError('invalid mutation accepted')
def verify():
    data=json.loads((HERE/'dual_v2.json').read_text(),object_pairs_hook=unique)
    demand(type(data) is list and data,'empty')
    roots=set()
    for a in data:
        t=check(a)
        demand(t not in roots,'duplicate root')
        roots.add(t)
        rejected(dict(a,Y=[-1]+a['Y'][1:]))
        rejected(dict(a,C=a['C']+[1]))
        rejected(dict(a,C=[True]+a['C'][1:]))
        rejected(dict(a,L=0))
        rejected(dict(a,C=[a['L']]+[0]*(a['d']-1),Y=[0]))
    print(len(roots),'integer certificates,',sum(n+1 for n,k,d in roots),'weights,',5*len(roots),'mutations rejected')
    table=(ROOT/'logs/grassl_v2.html').read_bytes()
    demand(hashlib.sha256(table).hexdigest()=='26245491ba119789eb338424ade4e6b5a74dd46e12df7cec47dd79845de4b0b6','source')
    T={(int(n),int(k)):list(map(int,b.split('-'))) for n,k,b in re.findall(r'&n=(\d+)&k=(\d+)">([0-9-]+)<',table.decode())}
    demand(set(T)=={(n,k) for n in range(1,257) for k in range(n+1)},'table grid')
    expected={}
    for N,b,d in roots:
        for j in range(b,N+1):
            for i in range(j,N+1):
                old=T[i,j][-1]
                if old>=d:
                    demand(T[i,j][0]<d,'lower-bound conflict')
                    expected[i,j]=min(d-1,expected.get((i,j),old))
    challenge=(ROOT/'v2/lean_project/Challenge.lean').read_text()
    theorems=dict(re.findall(r'theorem (\w+)\s*:(.*?) := by sorry',challenge,re.S))
    seen=set()
    with (HERE/'grassl_updates_v2.csv').open() as f:
        for r in csv.DictReader(f):
            n,k,lo,hi,up,gain=[int(r[x]) for x in ('n','k','d_lower_grassl','d_upper_grassl','d_upper_new','gain')]
            demand((n,k) not in seen and expected[n,k]==up and T[n,k]==[lo,hi] and gain==hi-up>0,'row')
            seen.add((n,k))
            demand(r['codetables_url']==f'https://www.codetables.de/QECC.php?q=4&n={n}&k={k}','URL')
            method=r['method']
            if method=='direct_rains_cert': N=n
            else:
                mm=re.fullmatch(r'propagation_from_\((\d+),(\d+),(\d+)\)',method)
                demand(mm is not None,'method')
                N,j,d=map(int,mm.groups())
                demand(N>n and j==k and d==up+1,'shortening')
            demand(any(i==N and b<=k and d==up+1 for i,b,d in roots),'no certificate')
            name=r['lean_theorem_name']
            demand(name.startswith('QEC.') and re.search(rf'¬ IsStabilizerCode {n} {k} {up+1}\b',theorems[name[4:]]),'statement')
    demand(seen==set(expected),'coverage')
    print(len(seen),'distinct cells, all integral bounds, URLs, source intervals, propagation chains and statements OK')
if __name__=='__main__':verify()
