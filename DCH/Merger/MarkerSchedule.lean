module

public import DCH.Merger.CreateShortcutStreak
public import DCH.Merger.MarkerDensity
import Mathlib.Tactic

/-! The ordered gaps consumed by Create Shortcuts. Outside the indicated polarity a scan may jump from one equality to the next without inspecting the other input. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

def MarkedColumn (E : Finset Point) (x : ℝ) := ∃q∈E,q.1=x

structure MarkerSchedule (Z : Set ℝ) (a b : ℝ) (E : Finset Point)
    (gs : List (MarkerGap S T H)) : Prop where
  order : a≤b
  bounded : ∀q∈E,q.1∈Icc a b
  width : ∀m∈gs,m.lo.1<m.hi.1
  ends : ∀m∈gs,m.lo∈E ∧ m.hi∈E
  sorted : gs.Pairwise (fun m n => m.hi.1≤n.lo.1)
  clear : ∀m∈gs,∀q∈E,q.1∉m.slab
  covers : ∀x∈Ioo a b,x∈Z → MarkedColumn E x ∨ ∃m∈gs,x∈m.slab

theorem MarkerSchedule.append (left : MarkerSchedule Z a b E gs)
    (right : MarkerSchedule Z b c F hs) (touch : b∈Z → MarkedColumn (E∪F) b) :
    MarkerSchedule Z a c (E∪F) (gs++hs) := by
  have lo (m) (mm : m∈gs) := (left.bounded _ (left.ends m mm).2).2
  have hi (m) (mm : m∈hs) := (right.bounded _ (right.ends m mm).1).1
  refine ⟨left.order.trans right.order,?_,?_,?_,List.pairwise_append.mpr
    ⟨left.sorted,right.sorted,fun m mm n mn => (lo _ mm).trans (hi _ mn)⟩,?_,?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · exact Icc_subset_Icc_right right.order (left.bounded _ h)
    · exact Icc_subset_Icc_left left.order (right.bounded _ h)
  · intro m mm
    exact (List.mem_append.mp mm).elim (left.width m) (right.width m)
  · intro m mm
    rcases List.mem_append.mp mm with h|h
    · exact ⟨Finset.mem_union_left _ (left.ends _ h).1,Finset.mem_union_left _ (left.ends _ h).2⟩
    · exact ⟨Finset.mem_union_right _ (right.ends _ h).1,Finset.mem_union_right _ (right.ends _ h).2⟩
  · intro m mm q hq
    rcases List.mem_append.mp mm with h|h <;> rcases Finset.mem_union.mp hq with u|u
    · exact left.clear _ h _ u
    · exact fun inside => inside.2.not_ge ((lo _ h).trans (right.bounded _ u).1)
    · exact fun inside => inside.1.not_ge ((left.bounded _ u).2.trans (hi _ h))
    · exact right.clear _ h _ u
  · intro x hx mz
    rcases lt_trichotomy x b with l|rfl|r
    · rcases left.covers x ⟨hx.1,l⟩ mz with ⟨q,mq,e⟩|⟨g,mg,t⟩
      · exact .inl ⟨q,Finset.mem_union_left _ mq,e⟩
      · exact .inr ⟨g,List.mem_append_left _ mg,t⟩
    · exact .inl (touch mz)
    · rcases right.covers x ⟨r,hx.2⟩ mz with ⟨q,mq,e⟩|⟨g,mg,t⟩
      · exact .inl ⟨q,Finset.mem_union_right _ mq,e⟩
      · exact .inr ⟨g,List.mem_append_right _ mg,t⟩

def MarkerSchedule.emit (m : MarkerGap S T H) := if m.lo.1<m.hi.1 then [m] else []

theorem MarkerSchedule.site (m : MarkerGap S T H) (ord : m.lo.1≤m.hi.1) :
    MarkerSchedule Z m.lo.1 m.hi.1 {m.lo,m.hi} (emit m) := by
  have bound : ∀q∈({m.lo,m.hi} : Finset Point),q.1∈Icc m.lo.1 m.hi.1 := by
    simp [ord]
  unfold emit
  split
  · rename_i w
    refine ⟨ord,bound,by simp [w],by simp,by simp,?_,fun _ h _ => .inr ⟨_,List.mem_cons_self,h⟩⟩
    simp [MarkerGap.slab]
  · rename_i w
    exact ⟨ord,bound,by simp,by simp,by simp,by simp,fun x h _ => (w (h.1.trans h.2)).elim⟩

theorem MarkerSchedule.skip (ord : a≤b) (excluded : ∀x∈Ioo a b,x∉Z)
    (bound : ∀q∈E,q.1∈Icc a b) : MarkerSchedule (S:=S) (T:=T) (H:=H) Z a b E [] :=
  ⟨ord,bound,by simp,by simp,by simp,by simp,fun x h hx => (excluded x h hx).elim⟩

end DCH.Merger
