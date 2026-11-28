import Lean
import BitRupTermBlocks

/-! A proof producer for ordinary typed Horn/resolution consequences.
The input file supplies only indices and literal lists. The generated
object has a universally quantified Boolean assignment and only invokes
earlier theorems, assumptions and the two Boolean cases. -/
namespace Census.BitRup.TermCompiler
open Lean Elab Command

structure Ref where
  id : Nat
  lits : Array Nat
deriving FromJson, Inhabited

structure Row extends Ref where
  refs : Array Ref
deriving FromJson, Inhabited

private def atom (s : String) := Name.str .anonymous s
private def variableOf (n : Name) : Expr := .fvar ⟨n⟩
private def binder (isTerm : Bool) (n : Name) (type body : Expr) (bi := BinderInfo.default) :=
  let result := body.abstract #[variableOf n]
  if isTerm then mkLambda n bi type result else mkForall n bi type result

private def qname (i : Nat) := Name.str `Census.P25TermReplay ("q" ++ toString i)
private def den (a : Expr) (l : Nat) :=
  let val := if l%2=0 then mkConst ``Bool.true else mkConst ``Bool.false
  mkApp3 (mkConst ``Eq [levelOne]) (mkConst ``Bool) (mkApp a (mkNatLit (l/2))) val

private def clauseBind (term : Bool) (a h : Expr) (lits : Array Nat) : Expr := Id.run do
  let mut result := h
  for i in [:lits.size] do
    let j := lits.size-1-i
    result := binder term (atom ("d" ++ toString j)) (den a lits[j]!) result
  return result

private def satArgs (assn hyp : Expr) (r : Ref) (vars : Std.HashMap Nat Expr) :
    Except String Expr := do
  let mut body := mkApp2 (mkConst (qname r.id)) assn hyp
  for l in r.lits do
    let some arg := vars[l]? | throw s!"missing denial for {l} in parent {r.id}"
    body := mkApp body arg
  return body

private def proof (r : Row) : Except String Declaration := do
  let an := atom "a"
  let hn := atom "H"
  let un := atom "u"
  let a := variableOf an
  let h := variableOf hn
  let base := mkApp (mkConst `Census.P25TermReplay.Base) a
  let aty := mkForall .anonymous .default (mkConst ``Nat) (mkConst ``Bool)
  let surround (isTerm : Bool) (body : Expr) :=
    binder isTerm an aty (binder isTerm hn base body) .implicit
  let ty := surround false (clauseBind false a (mkConst ``False) r.lits)
  let mut goals : Std.HashMap Nat Expr := {}
  for j in [:r.lits.size] do
    goals := goals.insert r.lits[j]! (variableOf (atom ("d" ++ toString j)))
  let mut available := goals
  let some last := r.refs.back? | throw "no final antecedent"
  for hint in r.refs.pop do
    let fresh := hint.lits.filter (fun l => !goals.contains l)
    let #[lit] := fresh | throw s!"non-unit parent {hint.id}"
    let contradiction ← satArgs a h hint (goals.insert lit (variableOf un))
    let impossible := binder true un (den a lit) contradiction
    let rule := if lit%2=1 then ``Terms.mustTrue else ``Terms.mustFalse
    let forced := mkApp2 (mkConst rule) (mkApp a (mkNatLit (lit/2))) impossible
    available := available.insert (lit ^^^ 1) forced
  let final ← satArgs a h last available
  return .thmDecl {name := qname r.id, levelParams := [], type := ty,
                   value := surround true (clauseBind true a final r.lits)}

elab "checked_rup_terms " path:str : command => do
  if debug.skipKernelTC.get (← getOptions) then
    throwError "kernel type checking is required"
  let src := (System.FilePath.mk (← getFileName)).parent.getD "."
  let bytes ← IO.FS.readFile (src / path.getString)
  let rows : Array Row ← IO.ofExcept (Json.parse bytes >>= fromJson?)
  for row in rows do
    let decl ← IO.ofExcept (proof row)
    liftCoreM (addDecl decl)

structure Binding where
  name : Name
  type : Expr
  value : Expr

private def abstractBinding (b : Binding) (term : Expr) : Expr :=
  mkLet b.name b.type b.value (term.abstract #[variableOf b.name])

private def factName (i : Nat) := atom ("c" ++ toString i)

private def applyFact (theorems : Std.HashMap Nat Expr) (r : Ref)
    (vars : Std.HashMap Nat Expr) : Except String Expr := do
  let some h := theorems[r.id]? | throw s!"no previous fact {r.id}"
  let mut t := h
  for l in r.lits do
    let some d := vars[l]? | throw s!"missing literal denial for {l}"
    t := mkApp t d
  return t

private def derive (a : Expr) (facts : Std.HashMap Nat Expr) (r : Row) : Except String Expr := do
  let mut goals : Std.HashMap Nat Expr := {}
  for j in [:r.lits.size] do
    goals := goals.insert r.lits[j]! (variableOf (atom ("d" ++ toString j)))
  let mut ctx := goals
  let some last := r.refs.back? | throw "no final antecedent"
  for hint in r.refs.pop do
    let #[lit] := hint.lits.filter (fun l => !goals.contains l) | throw s!"non-unit parent {hint.id}"
    let un := atom "u"
    let bad ← applyFact facts hint (goals.insert lit (variableOf un))
    let fn := if lit%2=1 then ``Terms.mustTrue else ``Terms.mustFalse
    let forced := mkApp2 (mkConst fn) (mkApp a (mkNatLit (lit/2))) (binder true un (den a lit) bad)
    ctx := ctx.insert (lit ^^^ 1) forced
  return clauseBind true a (← applyFact facts last ctx) r.lits

private def makeBlock (name table : Name) (rs : Array Row) : Except String Declaration := do
  let some head := rs[0]? | throw "empty theorem block"
  let start := head.id
  let an := atom "a"
  let hn := atom "H"
  let a := variableOf an
  let H := variableOf hn
  let bank := mkConst table
  let before := mkApp3 (mkConst ``Terms.Prior) bank a (mkNatLit start)
  let resultType := mkApp4 (mkConst ``Terms.Span) bank a (mkNatLit start) (mkNatLit rs.size)
  let aty := mkForall .anonymous .default (mkConst ``Nat) (mkConst ``Bool)
  let outer (isTerm : Bool) (body : Expr) := binder isTerm an aty (binder isTerm hn before body)
  let mut declarations : Array Binding := #[]
  let mut facts : Std.HashMap Nat Expr := {}
  let mut nodes : Array (Nat × Nat × Expr) := #[]
  for j in [:rs.size] do
    let row := rs[j]!
    if row.id != start+j then throw "non-contiguous theorem block"
    for ref in row.refs do
      if ref.id >= row.id then throw "forward reference"
      if !facts.contains ref.id then
        if ref.id >= start then throw "missing earlier row in block"
        let eq := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Nat) (mkNatLit start)
        let evidence := mkApp7 (mkConst ``Terms.previous) bank a (mkNatLit start)
          (mkNatLit ref.id) (mkNatLit (start-ref.id-1)) eq H
        let n := factName ref.id
        declarations := declarations.push ⟨n,clauseBind false a (mkConst ``False) ref.lits,evidence⟩
        facts := facts.insert ref.id (variableOf n)
    let t ← derive a facts row
    let n := factName row.id
    declarations := declarations.push ⟨n,clauseBind false a (mkConst ``False) row.lits,t⟩
    facts := facts.insert row.id (variableOf n)
    nodes := nodes.push (row.id,1,mkApp4 (mkConst ``Terms.single) bank a (mkNatLit row.id) (variableOf n))
  while nodes.size > 1 do
    let mut next := #[]
    for k in [:(nodes.size+1)/2] do
      let (s,m,v) := nodes[2*k]!
      if let some (_,n,w) := nodes[2*k+1]? then
        next := next.push (s,m+n,mkApp7 (mkConst ``Terms.join) bank a (mkNatLit s)
          (mkNatLit m) (mkNatLit n) v w)
      else next := next.push (s,m,v)
    nodes := next
  let mut body := nodes[0]!.2.2
  for binding in declarations.reverse do
    body := abstractBinding binding body
  return .thmDecl {name, levelParams := [], type := outer false resultType, value := outer true body}

elab "checked_rup_block " label:ident " using " table:ident " from " path:str : command => do
  if debug.skipKernelTC.get (← getOptions) then throwError "kernel type checking is required"
  let folder := (System.FilePath.mk (← getFileName)).parent.getD "."
  let rows : Array Row ← IO.ofExcept (Json.parse (← IO.FS.readFile (folder / path.getString)) >>= fromJson?)
  let decl ← IO.ofExcept (makeBlock label.getId table.getId rows)
  liftCoreM (addDecl decl)

end Census.BitRup.TermCompiler
