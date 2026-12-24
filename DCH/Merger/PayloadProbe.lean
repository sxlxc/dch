module

public import DCH.Merger.SliceCredit
import Mathlib.Tactic

/-! A refinement query on the actual stored input rows, including its
suspended continuation or both overlapping open child handles. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set OracleArray
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut}
local notation "Row" => SiteInput S
local notation "End" => SiteEnd S T H

structure PayloadState (S : Finset Point) where
  rows : Slice (SiteInput S)
  old : ProtectedColoring rows.size
  state : State old

namespace PayloadState

def fresh (s : Slice Row) : PayloadState S := ⟨s,Slice.all s.size,s.close⟩

def credit (s : PayloadState S) := closedCredit s.rows s.state

@[simp] theorem fresh_credit (s : Slice Row) : (fresh s).credit=sliceCredit s := rfl

end PayloadState

structure PayloadQuery (s : PayloadState S) (p q : End) where
  colors : ProtectedColoring s.rows.size
  bits : s.rows.Realizes (fun v => v.test p.redExit q.blueExit) colors
  change : s.old.Shrinks colors

namespace PayloadQuery
variable {s : PayloadState S} {p q : SiteEnd S T H}

def answer (f : PayloadQuery s p q) : Slice.Answer s.rows f.colors × ℕ := s.rows.query s.state f.change (fun v => v.test p.redExit q.blueExit) f.bits

def fresh {s : Slice Row} (h : SliceRows p.point q.point s) : PayloadQuery (.fresh s) p q :=
  let c := (h.colors (p:=p) (q:=q)).choose
  ⟨c,(h.colors (p:=p) (q:=q)).choose_spec,Slice.all_shrinks c⟩

theorem uncolored (f : PayloadQuery s p q) (i : ℕ) (hi : i < s.rows.size) (free : f.colors.Uncolored (i+1)) :
    let v := s.rows.get i hi
    ¬siteRed p.redExit v ∧ ¬siteBlue q.blueExit v := by
  obtain ⟨r,b⟩ := Prod.mk.inj (((s.rows.get i hi).test_eq p.redExit q.blueExit).symm.trans (f.bits i hi))
  simp only [decide_eq_decide] at r b
  exact ⟨fun h => free.1.not_ge (r.mp h),fun h => free.2.not_gt (b.mp h)⟩

end PayloadQuery

structure PayloadPivot {s : PayloadState S} {p q : SiteEnd S T H} (f : PayloadQuery s p q) where
  rank : ℕ
  bound : rank < s.rows.size
  free : f.colors.Uncolored (rank+1)
  observed : f.answer.1 = .cut (rank+1) free

namespace PayloadPivot
variable {s : PayloadState S} {p q : SiteEnd S T H} {f : PayloadQuery s p q}

def row (a : PayloadPivot f) : Row := s.rows.get a.rank a.bound

def left (a : PayloadPivot f) : Slice Row := s.rows.left (a.rank+1) a.bound

def right (a : PayloadPivot f) : Slice Row := s.rows.right (a.rank+1) a.bound

theorem geometry (a : PayloadPivot f) (rows : SliceRows p.point q.point s.rows) :
    a.row.p.1 ∈ Ioo p.point.1 q.point.1 ∧ (¬siteRed p.redExit a.row ∧ ¬siteBlue q.blueExit a.row) ∧
    SliceRows p.point a.row.p a.left ∧ SliceRows a.row.p q.point a.right := by
  have mem : a.row ∈ s.rows.items := by rw [row,←s.rows.atIndex a.rank a.bound]; apply List.getElem_mem
  have un := f.uncolored a.rank a.bound a.free
  exact ⟨p.pivot_interior q a.row (rows.contained a.row mem) un.1 un.2,un,rows.split a.bound⟩

theorem charge (a : PayloadPivot f) :
    f.answer.2+sliceCredit a.left+sliceCredit a.right ≤ s.credit+18 := by
  have h := search_credit s.rows s.state f.change (fun v => v.test p.redExit q.blueExit) f.bits
  dsimp only at h
  have obs := a.observed
  unfold PayloadQuery.answer at obs
  rw [obs] at h
  exact h

end PayloadPivot

/-- The stored result is available as input to a later query under a
shrinking red prefix and blue suffix. -/
structure PayloadPause {s : PayloadState S} {p q : SiteEnd S T H} (f : PayloadQuery s p q) where
  later : State f.colors
  covered : ∀ i, ¬ f.colors.Uncolored i
  observed : f.answer.1 = .pause later covered

def PayloadPause.saved {s : PayloadState S} {p q : SiteEnd S T H} {f : PayloadQuery s p q} (a : PayloadPause f) :
    PayloadState S := ⟨s.rows,f.colors,a.later⟩

theorem PayloadPause.charge {s : PayloadState S} {p q : SiteEnd S T H} {f : PayloadQuery s p q} (a : PayloadPause f) :
    f.answer.2+a.saved.credit ≤ s.credit+1 := by
  have h := search_credit s.rows s.state f.change (fun v => v.test p.redExit q.blueExit) f.bits
  dsimp only at h
  have obs := a.observed
  unfold PayloadQuery.answer at obs
  rw [obs] at h
  exact h

theorem PayloadQuery.dichotomy {s : PayloadState S} {p q : SiteEnd S T H} (f : PayloadQuery s p q) :
    Nonempty (PayloadPause f) ∨ Nonempty (PayloadPivot f) := by
  cases reply : f.answer.1 with
  | pause later cov => exact .inl ⟨⟨later,cov,reply⟩⟩
  | cut i free =>
    have val := free.real
    cases i with
    | zero => omega
    | succ i => exact .inr ⟨⟨i,val.2,free,reply⟩⟩

end DCH.Merger
