import re,os,sys
root='/home/user/erdos883/lean'
seen=set();ext=set();stack=['Erdos883.Final']
while stack:
    m=stack.pop()
    if m in seen: continue
    seen.add(m)
    p=os.path.join(root,*m.split('.'))+'.lean'
    src=open(p).read()
    # imports are at top; lean4 header
    for im in re.findall(r'^import\s+(\S+)',src,re.M):
        if im.startswith('Erdos883'): stack.append(im)
        else: ext.add(im)
for m in sorted(seen): print(m)
sys.stderr.write(f"{len(seen)} modules; external: {sorted(set(e.split('.')[0] for e in ext))}\n")
