module

public import DCH.Parametric.RecordPages
import Mathlib.Tactic

/-! Refine the charged record-local predicate by a measured scan of its
actual immutable line fields and ordinary sparse polynomial arithmetic.
The bound holds for every comparator call, independently of tree size. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
open Perturb Perturb.Sparse Cslib.Algorithms.Lean
open scoped Classical

def readExponent (p : Point) : List Row→TimeM ℕ ℕ
  | [] => ⟨0,1⟩
  | r::rs => if r.point=p then ⟨r.exponent,4⟩ else let z := readExponent p rs; ⟨z.ret,z.time+4⟩

theorem read_bound (p : Point) (rs : List Row) :
    (readExponent p rs).ret=lookup p rs ∧ (readExponent p rs).time≤4*rs.length+1 := by
  induction rs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons r rs ih =>
    simp only [readExponent,lookup,List.length_cons]
    split
    · exact ⟨rfl,by change 4≤_;omega⟩
    · exact ⟨ih.1,by change (readExponent p rs).time+4≤_;omega⟩

def expand (rs : List Row) : Expr→TimeM ℕ (List Term)
  | .scalar x => ⟨[(0,x)],1⟩
  | .ordinate p =>
    let read := readExponent p rs
    ⟨[(0,p.2),(2,p.1*p.1),(read.ret,1)],read.time+4⟩
  | .add a b => do
    let l ← expand rs a
    let r ← expand rs b
    append l r
  | .mul a b => do
    let l ← expand rs a
    let r ← expand rs b
    timesList r l

def Within {α : Type*} (a b : TimeM ℕ α) := a.ret=b.ret ∧ a.time≤40*b.time

theorem expand_cost (rs : List Row) (short : rs.length≤8) (e : Expr) :
    Within (expand rs e) (e.expand (fun p => lookup p rs)) := by
  induction e with
  | scalar => exact ⟨rfl,(by decide : 1≤40*1)⟩
  | ordinate p =>
    obtain ⟨read,cost⟩ := read_bound p rs
    refine ⟨by simp only [expand,Expr.expand,read],?_⟩
    change (readExponent p rs).time+4≤40*4;omega
  | add a b ia ib =>
    obtain ⟨ea,ca⟩ := ia;obtain ⟨eb,cb⟩ := ib
    simp only [Within,expand,Expr.expand,TimeM.ret_bind,TimeM.time_bind,ea,eb]
    exact ⟨trivial,by omega⟩
  | mul a b ia ib =>
    obtain ⟨ea,ca⟩ := ia;obtain ⟨eb,cb⟩ := ib
    simp only [Within,expand,Expr.expand,TimeM.ret_bind,TimeM.time_bind,ea,eb]
    exact ⟨trivial,by omega⟩

def signRead (rs : List Row) (e : Expr) : TimeM ℕ Ordering := do
  let terms ← expand rs e
  Sparse.sign terms

theorem sign_cost (rs : List Row) (short : rs.length≤8) (e : Expr) :
    Within (signRead rs e) (Symbolic.sign (fun p => lookup p rs) e) := by
  obtain ⟨ex,tm⟩ := expand_cost rs short e
  simp only [Within,signRead,Symbolic.sign,Expr.compare,TimeM.ret_bind,TimeM.time_bind,ex];exact ⟨trivial,by omega⟩

def form (rs : List Row) : Atom→TimeM ℕ Fraction
  | .bottom => ⟨⟨.scalar (-1),.scalar 1⟩,2⟩
  | .top => ⟨⟨.scalar 1,.scalar 1⟩,2⟩
  | .finite p => let z := signRead rs p;⟨⟨p,(.scalar 1 : Expr).add (magnitude z.ret p)⟩,z.time+4⟩

theorem form_cost (rs : List Row) (short : rs.length≤8) (a : Atom) :
    Within (form rs a) (a.form (fun p => lookup p rs)) := by
  cases a with
  | top | bottom => exact ⟨rfl,(by decide : 2≤40*2)⟩
  | finite p =>
    obtain ⟨sign,tm⟩ := sign_cost rs short p
    simp only [Within,form,Atom.form,sign];exact ⟨trivial,by omega⟩

def coordForm (rs : List Row) : Coord→TimeM ℕ Fraction
  | .key a => form rs a
  | .separator a b =>
    let l := form rs a
    let r := form rs b
    ⟨l.ret.mid r.ret,l.time+r.time+6⟩

theorem coord_cost (rs : List Row) (short : rs.length≤8) (a : Coord) :
    Within (coordForm rs a) (a.form (fun p => lookup p rs)) := by
  cases a with
  | key a => exact form_cost rs short a
  | separator a b =>
    obtain ⟨la,lc⟩ := form_cost rs short a;obtain ⟨ra,rc⟩ := form_cost rs short b
    simp only [Within,coordForm,Coord.form,la,ra];exact ⟨trivial,by omega⟩

def evaluate (a b : Cut) : TimeM ℕ Ordering :=
  let rs := a.origin++b.origin
  let l := coordForm rs a.logical
  let r := coordForm rs b.logical
  let z := signRead rs (l.ret.cross r.ret)
  ⟨z.ret,l.time+r.time+z.time+24⟩

theorem evaluate_cost (a b : Cut) : Within (evaluate a b) (test a b) := by
  let rs := a.origin++b.origin
  have small : rs.length≤8 := (List.length_append ..) ▸ Nat.add_le_add a.origin_size b.origin_size
  obtain ⟨la,lc⟩ := coord_cost rs small a.logical
  obtain ⟨rb,rc⟩ := coord_cost rs small b.logical
  obtain ⟨val,clock⟩ := sign_cost rs small ((a.logical.form (fun p => lookup p rs)).ret.cross (b.logical.form (fun p => lookup p rs)).ret)
  change (signRead rs ((coordForm rs a.logical).ret.cross (coordForm rs b.logical).ret)).ret=_ ∧ _;rw [la,rb]
  refine ⟨val,?_⟩
  change (coordForm rs a.logical).time+(coordForm rs b.logical).time+(signRead rs ((coordForm rs a.logical).ret.cross (coordForm rs b.logical).ret)).time+24≤
    40*((a.logical.form (fun p => lookup p rs)).time+(b.logical.form (fun p => lookup p rs)).time+_+4)
  rw [la,rb];dsimp [rs] at lc rc clock ⊢;omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
