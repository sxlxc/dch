module
public import DCH.Unified.Merger.ColumnRay.Oriented
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical
open DisjointCoreFront CertRefine PerturbCmp SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan

/-- Only existing named cells may be overwritten. -/
inductive Changes (ids : List ℕ) (h : Rows) : Rows → Prop
  | refl : Changes ids h h
  | write {g : Rows} {i : ℕ} (prev : Changes ids h g) (member : i ∈ ids)
      (old : i ∈ h) (row : Record) : Changes ids h (g.insert i row)

variable {ids : List ℕ} {h g a f : Rows}

theorem Changes.mem (c : Changes ids h g) (i : ℕ) : i ∈ g ↔ i ∈ h := by
  induction c with
  | refl => rfl
  | write _ _ old _ ih => rw [Finmap.mem_insert,ih];grind

theorem Changes.read (c : Changes ids h g) {i : ℕ} (away : i ∉ ids) :
    g.lookup i = h.lookup i := by
  induction c with
  | refl => rfl
  | write _ m _ _ ih => rw [Finmap.lookup_insert_of_ne _ (by grind),ih]

theorem Changes.frame (c : Changes ids h g) (heap : h = a ∪ f) (sep : a.Disjoint f)
    (inside : ∀ i ∈ ids, i ∈ f) :
    ∃ f', g = a ∪ f' ∧ a.Disjoint f' ∧ Changes ids f f' := by
  induction c with
  | refl => exact ⟨f,heap,sep,.refl⟩
  | @write u i _ m _ row ih =>
    obtain ⟨f',rfl,d,prior⟩ := ih
    have off : i ∉ a := fun p => sep i p (inside i m)
    refine ⟨f'.insert i row,?_,?_,prior.write m (inside i m) row⟩
    · apply Finmap.ext_lookup
      intro j
      by_cases e : j = i
      · subst j;rw [Finmap.lookup_insert,Finmap.lookup_union_right off,Finmap.lookup_insert]
      rw [Finmap.lookup_insert_of_ne _ e]
      by_cases mem : j ∈ a
      · rw [Finmap.lookup_union_left mem,Finmap.lookup_union_left mem]
      rw [Finmap.lookup_union_right mem,Finmap.lookup_union_right mem,Finmap.lookup_insert_of_ne _ e]
    intro j mj n
    rcases Finmap.mem_insert.mp n with rfl|p
    · contradiction
    exact d _ mj p

structure Shot where
  site : SiteData
  line : Line
  p : Word
  q : Word
  l : Word
  r : Word
  work : Word
  stop : Word

def Shot.bound (j : Shot) (back : Bool) := boundary j.site back
def Shot.cells (j : Shot) (back : Bool) := [j.site.addr,(j.bound back).addr,j.line.addr]
def Shot.startL (j : Shot) (back : Bool) (cur : Word) := if back then j.l else cur
def Shot.startR (j : Shot) (back : Bool) (cur : Word) := if back then cur else j.r
def Shot.header (j : Shot) (l r : Word) := siteRow j.site j.p j.q l r j.work

structure Present (h : Rows) (j : Shot) (back : Bool) : Prop where
  site : h.lookup j.site.addr = some (j.header j.l j.r)
  bound : h.lookup (j.bound back).addr = some (boundRow (j.bound back) j.stop)
  line : ∃ row, h.lookup j.line.addr = some row ∧
    Function.update (Function.update row 0 (.ptr j.line.a.cache)) 1 (.ptr j.line.b.cache) =
      lineRow j.line

variable {j : Shot} {back : Bool}
theorem Present.mem (p : Present h j back) : ∀ i ∈ j.cells back, i ∈ h := by
  intro i m
  simp [Shot.cells] at m
  rcases m with rfl|rfl|rfl
  · exact Finmap.mem_of_lookup_eq_some p.site
  · exact Finmap.mem_of_lookup_eq_some p.bound
  obtain ⟨_,lk,_⟩ := p.line
  exact Finmap.mem_of_lookup_eq_some lk

theorem Present.mono (p : Present h j back) (inc : Seed.Contains h g) : Present g j back :=
  ⟨inc _ _ p.site,inc _ _ p.bound,by
    obtain ⟨_,lk,e⟩ := p.line
    exact ⟨_,inc _ _ lk,e⟩⟩

theorem Present.keep (p : Present h j back) (c : Changes ids h g)
    (away : (j.cells back).Disjoint ids) : Present g j back := by
  constructor
  · rw [c.read (away (by simp [Shot.cells] : j.site.addr ∈ j.cells back))];exact p.site
  · rw [c.read (away (by simp [Shot.cells] : (j.bound back).addr ∈ j.cells back))];exact p.bound
  rw [c.read (away (by simp [Shot.cells] : j.line.addr ∈ j.cells back))];exact p.line

end DCH.Unified.Merger.ColumnRay
