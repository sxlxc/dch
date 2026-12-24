module
public import DCH.Unified.Merger.DisjointCore.IndexedOwner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row)
open scoped Classical

abbrev IncidentTable := Loc → IncidentRec

def IncidentRec.assign (u : IncidentRec) (a b c d : IncidentRec) (i : ℕ) : IncidentRec :=
  {u with
    contactLeft := if a.addr = u.addr then some i else u.contactLeft
    contactRight := if b.addr = u.addr then some i else u.contactRight
    sourceLeft := if c.addr = u.addr then some i else u.sourceLeft
    sourceRight := if d.addr = u.addr then some i else u.sourceRight}

def IncidentTable.assign (tab : IncidentTable) (o : OwnerRec) : IncidentTable :=
  fun v => (tab v).assign (tab o.left) (tab o.right) (tab o.leftSrc) (tab o.rightSrc) o.addr

variable {h : Heap} {a b c d u : IncidentRec} {o : OwnerRec} {i : ℕ}

theorem setOwners_away (ha : a.addr ≠ i) (hb : b.addr ≠ i) (hc : c.addr ≠ i) (hd : d.addr ≠ i) :
    (setOwners h a b c d o).lookup i = h.lookup i := by
  simp only [setOwners,updField_lookup_ne _ _ (mt Option.some.inj ha),
    updField_lookup_ne _ _ (mt Option.some.inj hb),updField_lookup_ne _ _ (mt Option.some.inj hc),
    updField_lookup_ne _ _ (mt Option.some.inj hd)]

private def putAt (k i : ℕ) (j : Fin 10) (w : Word) (r : Row) :=
  if k = i then Function.update r j w else r

private theorem putAt_read {r : Row} (lk : h.lookup i = some r) (k : ℕ) (j : Fin 10) (w : Word) :
    (updField h (some k) j w).lookup i = some (putAt k i j w r) := by
  by_cases e : k = i
  · subst k
    rw [updField_lookup_self _ _ lk,putAt,ite_eq_left rfl]
  rw [updField_lookup_ne _ _ (mt Option.some.inj e),lk,putAt,ite_eq_right e]

private theorem get_putAt (k i : ℕ) (j : Fin 10) (w : Word) (r : Row) (f : Fin 10) :
    putAt k i j w r f = if f = j then (if k = i then w else r f) else r f := by
  by_cases e : k = i <;> simp [putAt,e,Function.update_apply]

/-- The four destinations can overlap. Each write changes only its own field. -/
theorem setOwners_read (lk : h.lookup u.addr = some (incidentRow u)) :
    (setOwners h a b c d o).lookup u.addr =
      some (incidentRow (u.assign a b c d o.addr)) := by
  unfold setOwners
  rw [putAt_read (putAt_read (putAt_read (putAt_read lk _ _ _) _ _ _) _ _ _) _ _ _]
  congr 1
  funext j
  fin_cases j <;> simp +decide only [get_putAt,ite_true,ite_false,IncidentRec.assign,incidentRow]
  all_goals simp [apply_ite optPtr]
  all_goals rfl

end DCH.Unified.Merger.DisjointCore
