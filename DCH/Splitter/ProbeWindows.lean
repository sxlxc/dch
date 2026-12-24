module

public import DCH.Splitter.ProbeFind
import Mathlib.Tactic

/-! Offset local colors to the ambient tree. The two boundary sentinels clip all tests to the current window, so a geometric callback is never required on a row discarded by an earlier split. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L}

def Span.pad (w : Span L) (c : ProtectedColoring w.size) : ProtectedColoring L.n :=
  ⟨⟨w.base+c.redEnd.val,by
      have h := c.redEnd.isLt
      unfold Span.size at h
      have := w.proper
      have := w.bounded
      omega⟩,
    ⟨w.base+c.beforeBlue.val,by
      have h := c.beforeBlue.isLt
      unfold Span.size at h
      have := w.proper
      have := w.bounded
      omega⟩⟩

variable {col later : ProtectedColoring w.size} {i : ℕ}

theorem Span.pad_changes (hm : col.Shrinks later) : (w.pad col).Shrinks (w.pad later) :=
  ⟨Nat.add_le_add_left hm.1 _,Nat.add_le_add_left hm.2 _⟩

theorem Span.offset (w : Span L) (col : ProtectedColoring w.size) (i : ℕ) :
    (w.pad col).Uncolored (w.base+i) ↔ col.Uncolored i := by
  simp [ProtectedColoring.Uncolored,pad]

theorem Span.within (hit : (w.pad col).Uncolored i) :
    w.base< i ∧ i≤w.past ∧ col.Uncolored (i-w.base) := by
  have h := col.beforeBlue.isLt
  have := w.proper
  unfold Span.size at h
  simp only [ProtectedColoring.Uncolored,pad] at hit ⊢
  omega

theorem Span.inspect (w : Span L) (col : ProtectedColoring w.size) (i : ℕ) :
    (w.pad col).inspect i=
      if i≤w.base then (true,false)
      else if w.past< i then (false,true)
      else col.inspect (i-w.base) := by
  have hr := col.redEnd.isLt
  have hb := col.beforeBlue.isLt
  have := w.proper
  unfold Span.size at hr hb
  unfold ProtectedColoring.inspect pad
  simp only
  split_ifs <;> simp only [Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not,
    decide_eq_decide] <;> omega

def Span.left (hit : (w.pad col).Uncolored i) : Span L :=
  ⟨w.base,i,(Span.within hit).1,(Span.within hit).2.1.trans w.bounded⟩

def Span.right (hit : (w.pad col).Uncolored i) : Span L :=
  ⟨i-1,w.past,by have := Span.within hit;omega,w.bounded⟩

/-- This is the complete active descriptor for a closed interval. -/
structure Closed (w : Span L) (col : ProtectedColoring w.size) where
  ends : Ends w
  position : Position w (w.pad col)

/-- Closing takes constant time. No subtree is copied. -/
def close (e : Ends w) : Closed w (Slice.all w.size) :=
  let c := w.pad (Slice.all w.size)
  have lower : w.base≤c.beforeBlue.val := Nat.le_add_right ..
  have upper : c.redEnd.val≤w.past := by
    change w.base+(w.past-w.base)≤w.past
    have := w.proper
    omega
  ⟨e,.up ⟨e.first,e.last,0,e.hfirst,e.hlast,w.base,w.past,
    ⟨w.proper.le,w.bounded,lower,upper⟩,⟨le_rfl,le_rfl⟩,
    ⟨e.low.le,e.high.ge⟩,by have := L.nonempty e.first;have := e.low;omega,
    by have := L.nonempty e.last;have := e.high;omega⟩ (fun _ _ _ => Nat.zero_le _)⟩

/-- An absolute key resides at each leaf and at its ancestral separators. -/
structure Ranked (L : Layout t) : Prop where
  low : ∀p,t.low p=L.start p
  high : ∀p,t.high p+1=L.stop p

theorem Ranked.key (keys : Ranked L) (hit : (w.pad col).Uncolored i) :
    L.Key (i-1) (i-1) := by
  have := Span.within hit
  have := w.bounded
  exact ⟨by omega,fun p => by rw [keys.low],fun p => by have := keys.high p;omega⟩

end Interval
end DCH.OracleArray.ProbeTree
