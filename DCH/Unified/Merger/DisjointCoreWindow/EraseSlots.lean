module
public import DCH.Unified.Merger.DisjointCoreWindow.Prepare
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open TieBookWrapper (Mem Micro)

def wiped (u a b c d : IncidentRec) : IncidentRec :=
  {u with
    contactLeft := if a.addr = u.addr then none else u.contactLeft
    contactRight := if b.addr = u.addr then none else u.contactRight
    sourceLeft := if c.addr = u.addr then none else u.sourceLeft
    sourceRight := if d.addr = u.addr then none else u.sourceRight}

def wipe (tab : IncidentTable) (o : OwnerRec) (v : Loc) :=
  wiped (tab v) (tab o.left) (tab o.right) (tab o.leftSrc) (tab o.rightSrc)

def eraseSlots (h : Heap) (a b c d : IncidentRec) :=
  updField (updField (updField (updField h (some a.addr) 0 .nil) (some b.addr) 1 .nil)
    (some c.addr) 2 .nil) (some d.addr) 3 .nil

def eraseIndex (h : Heap) (tab : IncidentTable) (o : OwnerRec) :=
  eraseSlots h (tab o.left) (tab o.right) (tab o.leftSrc) (tab o.rightSrc)

variable {h : Heap} {a b c d u : IncidentRec} {i : ℕ} {s : Mem} {o : OwnerRec}

private def blankAt (k i : ℕ) (j : Fin 10) (r : Row) :=
  if k = i then Function.update r j .nil else r

private theorem readBlank {r : Row} (lk : h.lookup i = some r) (k : ℕ) (j : Fin 10) :
    (updField h (some k) j .nil).lookup i = some (blankAt k i j r) := by
  by_cases e : k = i
  · subst k;rw [updField_lookup_self _ _ lk,blankAt,ite_eq_left rfl]
  rw [updField_lookup_ne _ _ (mt Option.some.inj e),lk,blankAt,ite_eq_right e]

private theorem fieldBlank (k i : ℕ) (j : Fin 10) (r : Row) (f : Fin 10) :
    blankAt k i j r f = if f = j then (if k = i then .nil else r f) else r f := by
  by_cases e : k = i <;> simp [blankAt,e,Function.update_apply]

theorem eraseSlots_read (lk : h.lookup u.addr = some (incidentRow u)) :
    (eraseSlots h a b c d).lookup u.addr = some (incidentRow (wiped u a b c d)) := by
  unfold eraseSlots
  rw [readBlank (readBlank (readBlank (readBlank lk _ _) _ _) _ _) _ _]
  congr 1
  funext j
  fin_cases j <;> simp +decide only [fieldBlank,ite_true,ite_false,wiped,incidentRow]
  all_goals simp [apply_ite optPtr]
  all_goals rfl

theorem eraseSlots_away (ha : a.addr ≠ i) (hb : b.addr ≠ i) (hc : c.addr ≠ i) (hd : d.addr ≠ i) :
    (eraseSlots h a b c d).lookup i = h.lookup i := by
  simp only [eraseSlots,updField_lookup_ne _ _ (mt Option.some.inj ha),
    updField_lookup_ne _ _ (mt Option.some.inj hb),updField_lookup_ne _ _ (mt Option.some.inj hc),
    updField_lookup_ne _ _ (mt Option.some.inj hd)]

def clearWrites : Micro := .seqList [.write 1 0 8,.write 2 1 8,.write 3 2 8,.write 4 3 8]
def clearSlots : Micro := .seq ownerPaths clearWrites

private theorem storeNil {i : Fin 16} {k : ℕ} {j : Fin 10} (base : s.reg i = .ptr k)
    (nil : s.reg 8 = .nil) (m : k ∈ s.heap.keys) :
    (Step.write i j 8).exec s = some {s with heap := updField s.heap (some k) j .nil} := by
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  simp [Step.exec,base,nil,updField,lk]

theorem clearSlots_exec {z} (cur : s.reg 5 = .ptr o.addr) (nil : s.reg 8 = .nil)
    (lk : s.heap.lookup o.addr = some (ownerRow o z))
    (l : OwnerPath s.heap o.left a) (r : OwnerPath s.heap o.right b)
    (u : OwnerPath s.heap o.leftSrc c) (v : OwnerPath s.heap o.rightSrc d) :
    ∃ t, clearSlots.exec s = some t ∧ t.heap = eraseSlots s.heap a b c d ∧
      t.reg 0 = s.reg 0 ∧ t.reg 5 = .ptr o.addr ∧ t.reg 8 = .nil ∧ t.reg 9 = s.reg 9 ∧
      t.reg 15 = s.reg 15 := by
  obtain ⟨t,go,h,ptr,la,lb,lc,ld,zero,eq,nine,last⟩ := ownerPaths_exec cur lk l r u v
  have at8 := eq.trans nil
  let w := {t with heap := updField t.heap (some a.addr) 0 .nil}
  let y := {w with heap := updField w.heap (some b.addr) 1 .nil}
  let q := {y with heap := updField y.heap (some c.addr) 2 .nil}
  let f := {q with heap := updField q.heap (some d.addr) 3 .nil}
  have keys {i} {row : Row} (e : s.heap.lookup i = some row) : i ∈ s.heap.keys :=
    Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some e)
  have run : clearSlots.exec s = some f := by
    rw [clearSlots,Step.exec,go,Option.bind_some]
    change (Step.seq (.write 1 0 8) (.seq (.write 2 1 8) (.seq (.write 3 2 8) (.write 4 3 8)))).exec t = _
    rw [Step.exec,storeNil (j:=0) la at8 (h.symm ▸ keys l.record),Option.bind_some]
    rw [Step.exec,storeNil (s:=w) (i:=2) (j:=1) lb at8 (by simpa [w,h] using keys r.record),Option.bind_some]
    rw [Step.exec,storeNil (s:=y) (i:=3) (j:=2) lc at8 (by simpa [y,w,h] using keys u.record),Option.bind_some]
    exact storeNil (s:=q) (i:=4) (j:=3) ld at8 (by simpa [q,y,w,h] using keys v.record)
  exact ⟨f,run,by simp [f,q,y,w,h,eraseSlots],zero,ptr,at8,nine,last⟩

end DCH.Unified.Merger.DisjointCoreWindow
