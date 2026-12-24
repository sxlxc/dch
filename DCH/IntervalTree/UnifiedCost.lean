module

public import DCH.IntervalTree.SplitHistory
public import DCH.IntervalTree.LocalTransition
import Mathlib.Tactic

/-! A common potential pays for ordinary edits, dirty heap evacuation,
and whole cascades of endpoint splits. A forced deletion is explicitly
charged to the failing handle's pre-operation historical size. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory
open Parametric Cslib.Algorithms.Lean Registry BTree.Addressed Finset
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

theorem changeLine_work (hp : VerticalHeap H D) (point : ℕ→Point) (m : Extents) (s : State H) (v : Valid hp point s)
    (dj : Distinct point s) (i : ℕ) (fresh : ∀ j, s.links.actual.owner j≠none → point j=point i → j=i)
    (dest : Option Placement) (U : Finset ℕ) (cap : ℕ)
    (old : ∀ u, s.links.actual.owner i=some u → u ∈ U) (target : ∀ z,dest=some z → z.node ∈ U)
    (before : ∀ u ∈ U, (s.heaps u).epoch.live+1 ≤ cap)
    (homes : ∀ j k, s.links.canonical.owner j=some k → k ∈ U)
    (after_ : ∀ u ∈ U, (contents (changeLine hp point m s i dest).ret u).card+1 ≤ cap) :
    let z := changeLine hp point m s i dest
    z.time+bank hp cap U z.ret ≤ bank hp cap U s+6*rate hp cap+52+surcharge hp m s i dest := by
  let mid := (revise hp point m s i dest).ret
  have bill := revise_work hp point m s v dj i fresh dest U cap old target before
  change (revise hp point m s i dest).time+bank hp cap U mid ≤ _ at bill
  have ⟨good,_,updated,_⟩ := revise_ok hp point m s v dj i fresh dest
  cases atU : s.links.actual.owner i with
  | none =>
    simp only [changeLine,atU,tidy]; change (revise hp point m s i dest).time+1+2+bank hp cap U mid ≤ _; omega
  | some k =>
    let repaired := repair hp point mid k
    have limit : ∀ u ∈ U,(contents repaired.ret u).card+1 ≤ cap := by simpa only [changeLine,atU,tidy] using after_
    have bill' := (repair_ok hp point mid good k).2.2.2.2 cap U (old _ atU) (fun a _ j hj => by
      change mid.links.canonical.owner a=some j at hj
      rw [show mid.links.canonical.owner=_ from updated] at hj
      by_cases eq : a=i
      · subst a; rw [Function.update_self] at hj
        obtain ⟨z,zEq,idEq⟩ := Option.map_eq_some_iff.mp hj; exact idEq ▸ target z zEq
      · rw [Function.update_of_ne eq] at hj; exact homes _ _ hj) limit
    change repaired.time+bank hp cap U repaired.ret ≤ _ at bill'
    simp only [changeLine,atU,tidy]; change (revise hp point m s i dest).time+repaired.time+2+bank hp cap U repaired.ret ≤ _; omega

theorem split_extras (hp : VerticalHeap H D) (point : ℕ→Point) (b : Bounds) (s : State H) (v : Valid hp point s)
    (e : Event) (u : ℕ) : extra (split hp point b s e).ret.links u ⊆ extra s.links u := by
  have ⟨valid,homes,actual,_⟩ := split_ok hp point b s v e
  intro i mem; obtain ⟨atU,off⟩ := ((populations valid.1 u).2.2.1 i).mp mem
  rw [actual] at atU
  by_cases touched : s.links.actual.owner i=some e.old
  · exact (off ((congrFun homes i).trans (by simpa [touched] using atU))).elim
  · have a : s.links.actual.owner i=some u := by simpa [touched] using atU
    have ne : u≠e.old := fun eq => touched (eq ▸ a)
    refine ((populations v.1 u).2.2.1 i).mpr ⟨a,fun c => off ?_⟩
    rw [homes]; simp [moveHome,c,Event.apply,ne]

theorem splits_bad (hp : VerticalHeap H D) (point : ℕ→Point) (b : Bounds) (s : State H) (v : Valid hp point s)
    (es : List Event) (U : Finset ℕ) : bad U (splits hp point b s es).ret.links ≤ bad U s.links := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    exact (sum_le_sum (s:=U) (fun k _ => card_le_card (split_extras hp point b _ (splits_ok hp point b s v es).1 e k))).trans ih

end DCH.IntervalTree.BucketMemory

namespace DCH.IntervalTree.Maintenance
open BTree Parametric Cslib.Algorithms.Lean Kinetic BucketMemory
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

theorem key_work {j} (hj : 256≤j) (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H)
    {bs activity} (r : Rep j hp point bs activity s.toState) (fields : s.Valid) (x : ℝ) (U : Finset ℕ)
    (few : bs.card≤blockCap j) (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint)
    (separate : PairSeparated (↑(bs.biUnion id) : Set Point)) (old : ∀ u ∈ s.endpoints.root.labels, u ∈ U)
    (support : ∀ e ∈ (Addressed.add (degree j) x s.endpoints).ret.2, e.sibling ∈ U ∧ e.parent ∈ U) :
    let base := Addressed.add (degree j) x s.endpoints
    let z := insertKey hp (degree j) point s x
    let K := rate hp (2*j^4)
    z.time+bank hp (2*j^4) U z.ret.db ≤ bank hp (2*j^4) U s.db+base.time+13*(s.endpoints.root.forget.height+1)+6+
      (base.ret.2.map (splitUnits (degree j) (chunkSize j) bs.card (RootAddr s.endpoints.root))).sum*(3*K+56) := by
  let g := degree j
  let base := Addressed.add g x s.endpoints
  let cap := 2*j^4
  let db := splits hp point s.bounds s.db base.ret.2
  obtain ⟨parts,origin⟩ := r.packed
  have bill := split_cascade_work hj hp point s.toState r.tree r.bounded r.home r.store r.inj bs parts origin few apart separate r.dense x U old support
  have extra := Nat.mul_le_mul_left (2*rate hp cap) (splits_bad hp point s.bounds s.db r.store base.ret.2 U)
  have ext := Addressed.putExtent_ok (epoch_parameters hj).1 x s.endpoints r.tree s.extents fields
  simp only [insertKey,ext.1,bank]
  change db.time+credit hp U db.ret ≤ credit hp U s.db+1+(base.ret.2.map _).sum*_ at bill
  change 2*rate hp cap*bad U db.ret.links ≤ 2*rate hp cap*bad U s.db.links at extra
  change (Addressed.putExtent g x s.endpoints s.extents).time+db.time+1+(credit hp U db.ret+2*rate hp cap*bad U db.ret.links) ≤ credit hp U s.db+2*rate hp cap*bad U s.db.links+base.time+_+6+_
  have overhead : (Addressed.putExtent g x s.endpoints s.extents).time≤base.time+13*(s.endpoints.root.forget.height+1)+4 := ext.2.2
  dsimp only [base,g,cap] at *
  omega

end DCH.IntervalTree.Maintenance
