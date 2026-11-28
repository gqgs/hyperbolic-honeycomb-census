"""Emit short word witnesses separating all ten full-link-group marked models."""
from collections import deque
import lzma
from pathlib import Path
import argparse
from three_cap_positive import table_data,lane
HERE=Path(__file__).resolve().parent

def data():
    entries=[]
    counts={}
    for line in lzma.decompress((HERE.parent/'paper/witnesses.txt.xz').read_bytes()).splitlines():
        family,sub,*chosen=map(int,line.split())
        if sub: continue
        k=counts.get(family,0); counts[family]=k+1
        p=f"p{family}_0"
        n,s1,s2,s3,t,_,rows,opt=table_data(p)
        ids=[]
        for row in rows:
            if any(i in ids for i in row): continue
            hit,=set(row).intersection(chosen)
            ids.insert(0,hit)
        e=sum(opt[i][1] for i in ids)
        steps=[[lane(col,x) for col in (e,s1,s2,s3)] for x in range(n)]
        entries.append((family,p,ids,e,steps,[lane(t,x) for x in range(n)]))
    if len(entries)!=10: raise ValueError("expected ten full-group representatives")
    return entries

def separators(x,y):
    X,t=x[-2:];Y,s=y[-2:]
    def word(root):
        queue=deque([(0,root,())]);seen={(0,root)}
        while queue:
            i,j,w=queue.popleft()
            if t[i]!=s[j]:return w
            for r in range(4):
                a,b=X[i][r],Y[j][r]
                if (a,b) not in seen:
                    seen.add((a,b));queue.append((a,b,w+(r,)))
        raise ValueError("coincident rooted languages")
    def ends(z,w,S):
        for r in w:z=S[z][r]
        return z
    words=set(map(word,range(len(Y))))
    stops={w:{j for j in range(len(Y)) if t[ends(0,w,X)]!=s[ends(j,w,Y)]} for w in words}
    open_=set(range(len(Y)));out=[]
    while open_:
        choice=min(words,key=lambda w:(-len(stops[w]&open_),len(w),w))
        out.append(list(choice));open_-=stops[choice];words.remove(choice)
    return out

def render():
    rows=data()
    fmt=lambda a: str(a).replace(" ","")
    out=["import EndpointGeometricCongruence","", "namespace Census.EndpointLanguage.Ten",
         "open Geometry UniversalSite RegisterGauge RegisterMarks UniversalCell EndpointRegister TrivialMask",
         "set_option maxHeartbeats 0","set_option maxRecDepth 100000","set_option Elab.async false",
         "structure Input where","  p : Problem","  word : Nat","  ids : List Nat","  hp : p∈suppliedTables",
         "  member : ids∈fullSolutions p","  assembly : assembled p ids=some word","  first : Fin p.n","",
         "def input : Fin 10 → Input"]
    for i,(f,p,ids,e,_,_) in enumerate(rows):
        pos={0:0,1:6,2:11,4:33,5:34}[f]
        mask=sum(1<<z for z in ids)
        out += [f"  | ⟨{i},_⟩ => ⟨{p},{e},{fmt(ids)},",
                f"      List.mem_of_getElem? (i := {pos}) (rfl : suppliedTables[{pos}]? = some {p}),",
                f"      List.mem_filter.mpr ⟨trace_selects {mask} _ _ (by decide +kernel),by decide +kernel⟩,",
                "      by decide +kernel,⟨0,by decide⟩⟩"]
    out += ["  | ⟨n+10,h⟩ => False.elim (by omega)","",
            "def Input.accept (I : Input) : Accepted I.p I.word := of_table I.hp (by",
            "  have ok := (List.mem_filter.mp I.member).2",
            "  simpa only [valid,I.assembly] using ok)","",
            "theorem Input.global (I : Input) : Develops I.hp I.accept I.first ∧ Eligible (family I.hp I.accept I.first) := by",
            "  obtain ⟨e,ass,a,all⟩ := eligible_of_solution I.hp I.member",
            "  have eq := Option.some.inj (ass.symm.trans I.assembly)",
            "  subst e","  exact ⟨(all I.first).1,(all I.first).2.2⟩","",
            "def T (i : Fin 10) : Tiling := ⟨_,(input i).global.2⟩","",
            "def words (i j : Fin 10) : List (List (Fin 4)) :=","  match i.val,j.val with"]
    nw=0; longest=0
    for i,x in enumerate(rows):
        for j in range(i+1,10):
            w=separators(x,rows[j]);nw+=len(w);longest=max(longest,max(map(len,w)))
            out.append(f"  | {i},{j} => {fmt(w)}")
    out += ["  | _,_ => []","", "def different (i j : Fin 10) : Bool :=",
            "  (List.finRange (input j).p.n).all fun z => (words i j).any fun w =>",
            "    stateType (run (input i).accept.rank (input i).first w) != stateType (run (input j).accept.rank z w)","",
            "private theorem differences : ∀ i j : Fin 10, i<j → different i j=true := by decide +kernel","",
            "theorem different_tilings {i j : Fin 10} (lt : i<j) : ¬ambient.r (T i) (T j) := by",
            "  intro same","  have decideEq := (ambient_iff_compare (input i).hp _ (input j).hp _",
            "    (input i).global.1 (input i).global.2 (input j).global.1 (input j).global.2).mp same",
            "  obtain ⟨b,agree⟩ := (fixed_root _ _ (input i).hp (input i).first).mp",
            "    ((compareRoots_iff _ _ (input i).hp _).mp decideEq)",
            "  have dif := List.all_eq_true.mp (differences i j lt) b (List.mem_finRange b)",
            "  obtain ⟨w,_,mismatch⟩ := List.any_eq_true.mp dif",
            "  exact (bne_iff_ne.mp mismatch) (agree w)","",
            "theorem distinct : Function.Injective (fun i : Fin 10 => Quotient.mk ambient (T i)) := by",
            "  intro i j h","  rcases lt_trichotomy i j with lt|eq|gt",
            "  · exact False.elim (different_tilings lt (Quotient.exact h))","  · exact eq",
            "  · exact False.elim (different_tilings gt (Quotient.exact h.symm))","",
            "#print axioms different_tilings","#print axioms distinct","end Census.EndpointLanguage.Ten",""]
    print("45 pairs,",nw,"test words, longest length",longest)
    return "\n".join(out)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--check',action='store_true');a=p.parse_args()
    path=HERE/'EndpointLanguageTen.lean';s=render()
    if a.check:
        if path.read_text()!=s:raise ValueError("changed ten-model certificates")
    else:path.write_text(s)
