module

public import DCH.Merger.SearchActivation
public import DCH.Merger.ReestablishReverseWing
public import DCH.Merger.ReestablishReverseOrigins
import Mathlib.Tactic

/-! The two ordered streams of resident splitter records, with their
actual geometric endpoints and handles. These lists describe a view of
existing cells. They are not traversals performed by a side change. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Exchange
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

structure Record (table : CandidateTable S) (T : Finset Point) (G : Finset Shortcut) where
  lo : SiteEnd S T G
  hi : SiteEnd S T G
  handle : HeldCell table lo hi

def Record.active (v : Record table T G) : Record table T G :=
  ⟨v.lo,v.hi,.payload v.handle.active⟩

def inside {a b : P} : Sites table a b → List (Record table T G)
  | .done _ => []
  | .step (.forward p q arc _ _) tail => ⟨p,q,.payload arc⟩ :: inside tail
  | .step (.reverse ..) tail => inside tail

def stored {a b : P} : HeldSites table a b → List (Record table T G)
  | .done _ => []
  | .step (p:=p) (q:=q) cell tail => ⟨p,q,cell⟩ :: stored tail

theorem stored_append {a b c : P} (l : HeldSites table a b) (r : HeldSites table b c) :
    stored (l.append r)=stored l++stored r := by
  induction l with
  | done => rfl
  | step _ _ ih => exact congrArg (_::·) (ih r)

def outside {bs : List (SiteBand S T G)} :
    Opposite (K:=K) other bs → List (Record other S K)
  | .done => []
  | .forward _ _ tail => outside tail
  | .reverse _ _ _ _ _ _ cells tail => stored cells ++ outside tail

/-- Both identities are on entire records, in order. In particular the
reverse view of a formerly forward cell still has its exact saved state. -/
structure Swapped {a b : P} {x y : Q}
    (s : Sites table a b) (r : Opposite (K:=K) other s.bands)
    (t : Sites other x y) (u : Opposite (K:=G) table t.bands) : Prop where
  forward : inside t=(outside r).map Record.active
  reverse : outside u=inside s

def credit (xs : List (Record table T G)) : ℕ := (xs.map (fun x => x.handle.energy)).sum

theorem credit_append (xs ys : List (Record table T G)) :
    credit (xs++ys)=credit xs+credit ys := by simp [credit]

theorem credit_active (xs : List (Record table T G)) :
    credit (xs.map Record.active) ≤ credit xs := by
  induction xs with
  | nil => exact le_rfl
  | cons r t ih =>
    simp only [credit,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add r.handle.active_energy ih

theorem credit_inside {a b : P} (s : Sites table a b) : credit (inside s)=s.energy := by
  induction s with
  | done => rfl
  | step cell tail ih =>
    cases cell with
    | forward => simp only [credit,inside,List.map_cons,List.sum_cons,HeldCell.energy,Sites.energy,Cell.energy] at ih ⊢; rw [ih]
    | reverse => simpa only [Sites.energy,Cell.energy,zero_add,inside] using ih

theorem credit_stored {a b : P} (h : HeldSites table a b) : credit (stored h)=h.energy := by
  induction h with
  | done => rfl
  | step c _ ih =>
    simp only [stored,credit,List.map_cons,List.sum_cons,HeldSites.energy] at ih ⊢
    rw [ih]

theorem credit_outside {bs : List (SiteBand S T G)} (r : Opposite (K:=K) other bs) :
    credit (outside r)=r.energy := by
  induction r with
  | done => rfl
  | forward _ _ _ ih => exact ih
  | reverse _ _ _ _ _ _ _ _ ih =>
    rw [outside,credit_append,credit_stored,ih,Opposite.energy]

end Exchange

end DCH.Merger
