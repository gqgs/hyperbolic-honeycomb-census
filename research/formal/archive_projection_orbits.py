"""Generate archive symmetry closures from checked original-table column permutations.

The identity rows, routed columns, and original ranked flag transports are
independent inputs. A transported real selector is related to its predecessor
by an ambient isometry, uniformly over all source and destination base flags.
"""
from argparse import ArgumentParser
from pathlib import Path
import shutil
from archive_projection_columns import HERE, BIG, SOURCES, buckets, bits, marks, sid
from archive_projection_switches import network,move
from archive_positive import tree
from p05_wide_symmetry import permutations,pack_indices
from endpoint_transport import packed


def emit(out):
    out.mkdir(parents=True,exist_ok=True)
    for name in ("ArchiveProjectionRoutingGeometry","ArchiveProjectionDisjoint"):
        shutil.copyfile(HERE/(name+".lean"),out/(name+".lean"))
    numeric=["ArchiveProjectionDisjoint"];geometry=["ArchiveProjectionRoutingGeometry"]
    def save(name,imports,space,lines,order):
        (out/(name+".lean")).write_text("\n".join([*("import "+i for i in imports),"namespace "+space,
            "open TrivialPositive EndpointTransport","set_option maxRecDepth 120000","set_option maxHeartbeats 0",
            "set_option exponentiation.threshold 35000",*lines,"end "+space,""]))
        order.append(name)
    for s in SOURCES:
        S=sid(s);width=BIG[s];w=10 if s=="p0_5" else 9
        space="Census.ArchiveProjection.Routing."+S
        tables="TrivialPositive"+S+"N"+str(width)
        stem="ArchiveOrbit"+S
        identity="Identity."+S+".selected";names={};charts={};rules={};roots={}
        masks=marks(s,[]);index={m:i for i,m in enumerate(masks)}
        for k,flags,cs in permutations(int(s[1]),int(s[-1]),[1,2]):
            assert all(cs[cs[i]]==i for i in range(len(cs)))
            assert all(flags[flags[i]]==i for i in range(len(flags)))
            p="G"+str(k);roots[k]=flags[0];name=stem+p;charts[k]=cs
            rules[k]=network([index[sum(1<<cs[i] for i in bits(m))] for m in masks])
            if s=="p0_5":
                names[k]=("P05RelabelG"+str(k),"P05Relabel.c"+str(k),"P05Relabel.compatible"+str(k))
                continue
            data=name+"Code";c="wide"+str(k)
            code=f"⟨{hex(packed(flags))},{hex(packed(flags))},{pack_indices(cs,w)},{pack_indices(cs,w)}⟩"
            save(data,["EndpointTransportWide","TrivialPositive","Tables"],space,[
                f"def {c} : Code := {code}",f"private theorem pos{k} : pointsOK {s} {s} {c}=true := by decide +kernel",
                f"private theorem inv{k} : pointsOK {s} {s} {c}.swap=true := by decide +kernel",
                f"theorem compatibleOf{k} (h : chartRangeAt {w} {s} {s} {c} 0 {s}.options.size=true) : WideCompatible {s} {s} {c} {w} := compatible_at {w} _ _ _ pos{k} inv{k} h",
                f"def chartGood{k} := chartsAt {w} {s} {s} {c}"],numeric)
            parts=[];checks=[]
            for i in range(0,len(cs),8):
                part=name+f"A{i:03}";n=min(8,len(cs)-i)
                if k==1 and i<112:
                    ar=[f"theorem h{k}_{i} : sections chartGood{k} {i} {n}=true := by decide +kernel"]
                else:
                    ar=[];ss=[]
                    for j in range(i,i+n,2):
                        m=min(2,i+n-j);t=f"s{k}_{j}"
                        ar.append(f"private theorem {t} : sections chartGood{k} {j} {m}=true := by decide +kernel")
                        ss.append(t)
                    joined=tree(ss,lambda a,b:f"(sections_join {a} {b})")
                    ar.append(f"theorem h{k}_{i} : sections chartGood{k} {i} {n}=true := {joined}")
                save(part,[data],space,ar,numeric)
                parts.append(part);checks.append(f"h{k}_{i}")
            # Supply lengths explicitly to avoid definitional-equality search on large values.
            def join(lo,hi):
                if hi==lo+1:return checks[lo]
                mid=(lo+hi)//2; a=8*lo;b=min(8*mid,len(cs));d=min(8*hi,len(cs))
                return f"(@sections_join chartGood{k} {a} {b-a} {d-b} {join(lo,mid)} {join(mid,hi)})"
            save(name,parts,space,[f"theorem wideCompatible{k} : WideCompatible {s} {s} {c} {w} := compatibleOf{k} {join(0,len(parts))}"],numeric)
            names[k]=(name,c,f"wideCompatible{k}")
        packet=buckets(s)
        initial=sum(mask for (target,r,_,_),mask in packet.items() if target==s and r==0)
        want=sum(mask for (target,_,_,_),mask in packet.items() if target==s)
        assert initial.bit_count() in (3032,3682)
        ops=[1,2,1] if s=="p0_5" else [1,2]
        lines=[];regions=[initial];src=identity;prefix="P00" if s=="p0_5" else "P10"
        geom=[f"private theorem base : CoveredRegion {s} {tables}.columns {src} := Identity.{S}.covered"]
        for j,k in enumerate(ops,1):
            nxt=move(rules[k],regions[-1]);total=regions[-1]|nxt;regions.append(total)
            lines.extend([f"def extra{j} : Nat := {hex(nxt)}",f"def region{j} : Nat := {hex(total)}",
                f"theorem step{j} : run G{k}.layers {src}=extra{j} := by decide +kernel",
                f"theorem union{j} : {src} ||| extra{j}=region{j} := by decide +kernel"])
            comp,code,term=names[k];last="base" if j==1 else f"covered{j-1}"
            geom.extend([f"private theorem extraCovered{j} : CoveredRegion {s} {tables}.columns extra{j} := by",
                f"  apply advance (c:={code}) (w:={w}) {term} ArchiveCoverage.LargeMaps.fixed{S}To{S}R{roots[k]}",
                f"    (fun i hi => ({term}.charts i hi).leftInv) ArchiveCoverage.LargeMaps.clean{S} TrivialMask.good_{s}.toLayout _ {last}",
                f"  exact columns G{k}.legal step{j} G{k}.all",
                f"theorem covered{j} : CoveredRegion {s} {tables}.columns region{j} := union{j} ▸ joined {last} extraCovered{j}"])
            src=f"region{j}"
        assert regions[-1]==want,(s,regions[-1].bit_count(),want.bit_count())
        earlier=f"ArchiveProjection.{S}.live{prefix}"
        lines.append(f"theorem separate : {earlier} &&& {src}=0 := by decide +kernel")
        endpoints=[]
        lines.append("private theorem add {f : Nat → Bool} {s n k a b : Nat} (l : (List.range' s n).countP f=a) (r : (List.range' (s+n) k).countP f=b) : (List.range' s (n+k)).countP f=a+b := by rw [←List.range'_append_1,List.countP_append,l,r]")
        for lo in range(0,width,256):
            n=min(256,width-lo);v=(want>>lo & ((1<<n)-1)).bit_count()
            key=f"c{lo}";lines.append(f"private theorem {key} : (List.range' {lo} {n}).countP {src}.testBit={v} := by decide +kernel")
            endpoints.append((lo,n,v,key))
        def fold(a,b):
            if a+1==b:return endpoints[a]
            m=(a+b)//2;lo,n,v,h=fold(a,m);_,k,w,t=fold(m,b);key=f"q{lo}_{n+k}"
            lines.append(f"private theorem {key} : (List.range' {lo} {n+k}).countP {src}.testBit={v+w} := @add {src}.testBit {lo} {n} {k} {v} {w} {h} {t}")
            return lo,n+k,v+w,key
        _,_,v,h=fold(0,len(endpoints))
        lines.extend([f"theorem size : (List.range {width}).countP {src}.testBit={v} := by rw [List.range_eq_range']; exact {h}",
            f"theorem total : (List.range {width}).countP ({earlier} ||| {src}).testBit={v+(7034 if S=='P05' else 10112)} := by",
            f"  rw [count_disjoint _ separate,ArchiveProjection.{S}.size{prefix},size]","#print axioms total"])
        mod=stem+"Numbers";deps=["ArchiveProjectionDisjoint",*(f"ArchiveSwitch{S}G{k}Checked" for k in (1,2))]
        # EndpointTransport comes from each compatible code. Only the numeric record is imported here.
        save(mod,[*deps,"EndpointTransportWide"],space,lines,numeric)
        geom.extend([f"theorem properAndSelf : CoveredRegion {s} {tables}.columns ({earlier} ||| {src}) :=",
            f"  joined ArchiveProjection.{S}.cover{prefix} covered{len(ops)}","#print axioms properAndSelf"])
        save(stem+"Geometry",[mod,"ArchiveProjectionRoutingGeometry","ArchiveProjection"+S+"IdentityGeometry",
            f"ArchiveProjection{S}{prefix}Geometry",*(t[0] for t in names.values())],space,geom,geometry)
        print(s, [r.bit_count() for r in regions], v,flush=True)
    for f,v in (("orbit-numeric.modules",numeric),("orbit-geometry.modules",geometry)):
        (out/f).write_text("\n".join(v)+"\n")


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__);ap.add_argument("out",type=Path)
    emit(ap.parse_args().out)
