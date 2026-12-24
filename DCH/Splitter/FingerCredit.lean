module

public import DCH.FingerTree.MeasuredSplit
public import DCH.SplitArray
import Mathlib.Tactic

/-! The two inclusive outputs share the pivot. Their combined size therefore
exceeds the input size by one. Account for the actual (2,4)-tree split with
the exact size potential, including the case in which one child is a singleton. -/

@[expose] public section
namespace DCH.FingerTree
variable {α : Type*}

def sizeCredit (n : ℕ) := 5*SplitArray.potential n

theorem log2_mono_of_le {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases hz : a = 0
  · simp [hz]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr ((Nat.log2_self_le hz).trans h)

theorem sizeCredit_extend (n : ℕ) : sizeCredit (n+1) ≤ sizeCredit n + 15 := by
  have hh : n.log2 ≤ (n+1).log2 := log2_mono_of_le (Nat.le_succ n)
  have h := Nat.log2_le_self n
  have h' := Nat.log2_le_self (n+1)
  dsimp [sizeCredit,SplitArray.potential]
  omega

theorem sizeCredit_delete {n : ℕ} (hn : n ≠ 0) : sizeCredit (n-1) ≤ sizeCredit n+15 := by
  have hh := SplitArray.delete_credit (Nat.pos_of_ne_zero hn)
  dsimp [sizeCredit]
  omega

/-- Nonnegative additional potential used by the open splitter and retained
during a suspended search. -/
def Cursor.splitCredit (s : Cursor α) := s.credit+sizeCredit s.items.length

theorem split_amortized (p : Path α 0) (m : Marked p) (x : α) :
    let r := (fingerSplit p m x).val
    r.2.2 + r.1.splitCredit + r.2.1.splitCredit ≤ (Cursor.mk 0 (.leaf x) p).splitCredit+65 := by
  let r := (fingerSplit p m x).val
  obtain ⟨hl,hr,ha⟩ := (fingerSplit p m x).property
  change r.1.items = _ at hl
  change r.2.1.items = _ at hr
  change r.2.2+r.1.credit+r.2.1.credit ≤ _ at ha
  let a := p.before.length
  let b := p.after.length
  have lsz : r.1.items.length = a+1 := by rw [hl]; simp [a]
  have rsz : r.2.1.items.length = b+1 := by rw [hr]; simp [b]
  have old : (Cursor.mk 0 (.leaf x) p).items.length = a+(b+1) := by
    change (p.fill [x]).length = _
    rw [p.fill_eq]
    simp [a,b]
  have pc := SplitArray.split_credit a (b+1)
  have ext := sizeCredit_extend a
  have le : min a b ≤ min a (b+1) := by omega
  have log := log2_mono_of_le le
  change r.2.2+r.1.credit+r.2.1.credit ≤ p.credit+15*(min a b).log2+35 at ha
  change r.2.2+(r.1.credit+sizeCredit r.1.items.length)+(r.2.1.credit+sizeCredit r.2.1.items.length) ≤
    p.credit+0+sizeCredit (Cursor.mk 0 (.leaf x) p).items.length+65
  rw [lsz,rsz,old]
  dsimp [sizeCredit] at ext ⊢
  omega

end DCH.FingerTree
