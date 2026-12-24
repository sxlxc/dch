module

public import DCH.IntervalTree.BucketSplit
import Mathlib.Tactic

/-! A public endpoint insertion updates both the search topology and its
resident secondary heaps. Active lines in split nodes return to their
computed LCA. The physical spans of all other active lines still cover
their former activity. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Parametric Cslib.Algorithms.Lean Set
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

structure State (H : Type) where
  endpoints : Addressed.State
  db : BucketMemory.State H
  bounds : BucketMemory.Bounds

def State.Canonical (s : State H) := ∀ i u, s.db.links.canonical.owner i=some u →
  (s.bounds i).1 ≤ (s.bounds i).2 ∧ s.endpoints.root.Owns (s.bounds i).1 (s.bounds i).2 u

def State.Covers (s : State H) (activity : ℕ → Set ℝ) := ∀ i, (activity i).Nonempty →
  (∃ u, s.db.links.canonical.owner i=some u) ∧ activity i ⊆ Icc (s.bounds i).1 (s.bounds i).2 ∧
  ∃ z ∈ s.endpoints.root.sites, s.db.links.actual.owner i=some z.addr ∧ activity i ⊆ z.span

def extend (g : ℕ) (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (x : ℝ) : TimeM ℕ (State H) :=
  let inserted := Addressed.add g x s.endpoints
  let moved := BucketMemory.splits hp point s.bounds s.db inserted.ret.2
  ⟨⟨inserted.ret.1,moved.ret,s.bounds⟩,inserted.time+moved.time+1⟩

theorem owner_site {g a b u} {rt : Addressed.Root} (v : rt.forget.Valid g) (ord : a ≤ b)
    (owned : rt.Owns a b u) : ∃ z ∈ rt.sites, z.addr=u ∧ Icc a b ⊆ z.span := by
  cases rt with
  | empty => contradiction
  | live h t =>
    let o := (Addressed.locate a b h t).ret
    have p : Addressed.Owner a b h t u := owned
    exact ⟨o,Addressed.locate_present ..,p.locate v ord,(Addressed.locate_ok t v a b ord p.both.1 p.both.2).2.1⟩

theorem extend_ok {g : ℕ} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ → Point)
    (activity : ℕ → Set ℝ) (s : State H) (x : ℝ) (wf : s.endpoints.Valid g)
    (heaps : BucketMemory.Valid hp point s.db) (homes : s.Canonical) (cover : s.Covers activity) :
    let out := (extend g hp point s x).ret
    out.endpoints.Valid g ∧ BucketMemory.Valid hp point out.db ∧ out.Canonical ∧ out.Covers activity := by
  let added := (Addressed.add g x s.endpoints).ret
  let newdb := (BucketMemory.splits hp point s.bounds s.db added.2).ret
  have tree : added.1.Valid g := (Addressed.add_valid hg x s.endpoints wf).1
  have ⟨valid,assign,actual⟩ := BucketMemory.splits_ok hp point s.bounds s.db heaps added.2
  change newdb.links.canonical.owner = _ at assign
  have redirect (i u) (eq : s.db.links.canonical.owner i=some u) :
      newdb.links.canonical.owner i = some (Addressed.redirect (s.bounds i).1 (s.bounds i).2 added.2 u) := by
    rw [assign]; simp [BucketMemory.finalHome,eq]
  have canonical : (extend g hp point s x).ret.Canonical := by
    intro i u hu
    change newdb.links.canonical.owner i=some u at hu
    cases old : s.db.links.canonical.owner i with
    | none => rw [assign] at hu; simp [BucketMemory.finalHome,old] at hu
    | some k =>
      obtain ⟨ord,prior⟩ := homes i k old
      have eq := Option.some.inj ((redirect i k old).symm.trans hu)
      exact ⟨ord,eq ▸ Addressed.update_owner ord hg _ wf x k prior⟩
  refine ⟨tree,valid,canonical,?_⟩
  intro i nonempty
  obtain ⟨⟨k,prevHome⟩,bounded,z,was,position,span⟩ := cover i nonempty
  let dest := Addressed.redirect (s.bounds i).1 (s.bounds i).2 added.2 k
  have assigned : newdb.links.canonical.owner i=some dest := redirect _ _ prevHome
  refine ⟨⟨dest,assigned⟩,bounded,?_⟩
  have formula := actual i
  change newdb.links.actual.owner i = _ at formula
  by_cases affected : BucketMemory.touched added.2 (s.db.links.actual.owner i)
  · rw [ite_eq_left affected,←assign,assigned] at formula
    have owned := canonical i dest assigned
    obtain ⟨site,seen,addr,wide⟩ := owner_site tree.1 owned.1 owned.2
    exact ⟨site,seen,addr ▸ formula,bounded.trans wide⟩
  · rw [ite_eq_right affected,position] at formula
    have intact : z.addr ∉ added.2.map Addressed.Event.old := fun hit => affected ⟨_,hit,position⟩
    obtain ⟨site,seen,addr,_,wide⟩ := Addressed.update_span hg s.endpoints wf x z was intact
    exact ⟨site,seen,addr ▸ formula,span.trans wide⟩

end DCH.IntervalTree.Maintenance
