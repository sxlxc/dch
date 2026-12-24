module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowNames
import Mathlib.Tactic

/-! Recover the cursor at the retired column. The forward walk starts immediately after the left wing and cannot go beyond the first right-wing sample. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open Reestablish

theorem finger_slice {L a m b : List Point} {x : ℝ} (c : Reestablish.Cursor L x)
    (sorted : L.Pairwise fun p q => p.1<q.1) (repr : L=a.reverse++m++b)
    (left : ∀p∈a,p.1≤x) (right : ∀p∈b,x<p.1) :
    (upper x (m++b)).rest=c.after ∧ (upper x (m++b)).visits≤m.length+1 := by
  have order := sorted
  rw [repr,List.append_assoc] at order
  have take := MarkerGap.readWhile_spec (accept true x) (m++b) (List.pairwise_append.mp order).2.1
    (fun _ _ h m => decide_eq_true (h.le.trans (of_decide_eq_true m)))
  have clip : L.filter (fun p => !(accept true x p))=c.after := by
    have split := c.repr
    have lower : c.before.reverse.filter (fun p => !(accept true x p))=[] :=
      List.filter_eq_nil_iff.mpr fun p h => by simp [accept,c.lower p (List.mem_reverse.mp h)]
    have higher : c.after.filter (fun p => !(accept true x p))=c.after :=
      List.filter_eq_self.mpr fun p h => by simp [accept,c.upper p h]
    exact (congrArg (List.filter (fun p => !(accept true x p))) split).trans (by
      rw [List.filter_append,lower,higher,List.nil_append])
  have first : a.reverse.filter (fun p => !(accept true x p))=[] :=
    List.filter_eq_nil_iff.mpr fun p h => by simp [accept,left p (List.mem_reverse.mp h)]
  have last : b.filter (accept true x)=[] :=
    List.filter_eq_nil_iff.mpr fun p h => by simp [accept,(right p h).not_ge]
  constructor
  · exact take.2.trans (by
      apply Eq.trans _ clip
      simp only [repr,List.append_assoc,List.filter_append,first,List.nil_append])
  rw [upper,(MarkerGap.readWhile_cost ..).2,take.1,List.filter_append,last,List.append_nil]
  exact Nat.add_le_add_right (List.length_filter_le ..) _

theorem after_left {h L loc a m b} (th : Thread h L loc)
    (repr : L=a.reverse++m++b) (has : a≠[]) :
    ∃i,wingEnd loc a=.ptr i ∧ read h i 6=some (wingEnd loc (m++b)) ∧ Links h 6 ((m++b).map loc) .nil := by
  cases a with
  | nil => contradiction
  | cons p ps =>
    have path := th.paths.forward
    rw [repr,List.reverse_cons,List.append_assoc,List.append_assoc,List.cons_append,List.nil_append,
      List.map_append,links_append] at path
    exact ⟨loc p,rfl,by cases e : m++b <;> rw [e] at path <;> exact path.2.1,path.2.2⟩

theorem after_right {h L loc x} (th : Thread h L loc)
    (c : Reestablish.Cursor L x) (span : InnerSpan L x) :
    ∃i,wingEnd loc c.after=.ptr i ∧ read h i 1=some (wingEnd loc c.before) := by
  obtain ⟨p,m,hi⟩ := span.2
  rw [c.repr] at m
  have inside := (List.mem_append.mp m).resolve_left fun hit => hi.not_ge (c.lower _ (List.mem_reverse.mp hit))
  have path := th.paths.backward
  have shape := c.repr
  rw [shape,List.map_append,List.map_reverse,List.reverse_append,List.reverse_reverse] at path
  cases e : c.after with
  | nil => rw [e] at inside;contradiction
  | cons q qs =>
    rw [e,List.map_cons,List.reverse_cons,List.append_assoc,links_append] at path
    have same : nextAt (c.before.map loc) .nil=wingEnd loc c.before := by cases c.before <;> rfl
    exact ⟨loc q,rfl,same ▸ path.2.1⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
