module
public import DCH.Unified.Merger.ColumnRay.Guards
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

variable {v : Window} {p : Loc → Bool} {g : Slots} {m : List Loc}

def otherSide (p : Loc → Bool) := fun v => !p v
theorem slot_filter (p : Loc → Bool) (a : Option Loc) :
    (a.filter p).toList = a.toList.filter p := by
  cases a with
  | none => rfl
  | some v => cases e : p v <;> simp [Option.filter,e]

theorem padding_filter {vs l r} (h : Padding vs l m r) (p : Loc → Bool) :
    Padding (vs.filter p) (l.filter p) (m.filter p) (r.filter p) := by
  refine ⟨by simp [h.parts],fun _ a => h.west _ (List.mem_filter.mp a).1,
    fun _ a => h.inner _ (List.mem_filter.mp a).1,fun _ a => h.east _ (List.mem_filter.mp a).1,
    (List.length_filter_le ..).trans h.lsize,(List.length_filter_le ..).trans h.rsize,
    h.sorted.sublist ((List.filter_sublist ..).map _)⟩

def Pieces (v : Window) (p : Loc → Bool) (g : Slots) (m : List Loc) :=
  Padding v.left (westSlots p g).left (m.filter p) (westSlots p g).right ∧
  Padding v.right (eastSlots p g).left (m.filter (otherSide p)) (eastSlots p g).right ∧
  m = m.filter p ++ m.filter (otherSide p)

theorem pieces (h : Padding v.all g.left m g.right) (part : Partition p v.left v.right) :
    Pieces v p g m := by
  have a : v.all.filter p = v.left := by
    rw [Window.all,List.filter_append,List.filter_eq_self.mpr part.1,
      List.filter_eq_nil_iff.mpr (fun z hz => by simp [part.2 z hz]),List.append_nil]
  have b : v.all.filter (otherSide p) = v.right := by
    rw [Window.all,List.filter_append,List.filter_eq_nil_iff.mpr
      (fun z hz => by simp [otherSide,part.1 z hz]),List.nil_append]
    exact List.filter_eq_self.mpr (fun z hz => by simp [otherSide,part.2 z hz])
  have l := padding_filter h p
  have r := padding_filter h (otherSide p)
  rw [a] at l;rw [b] at r
  refine ⟨?_,?_,?_⟩
  · simpa only [westSlots,Slots.left,Slots.right,keepL,slot_filter,List.filter_append] using l
  · simp only [eastSlots,Slots.left,Slots.right,keepR,slot_filter,List.filter_append] at r ⊢;exact r
  have sub : m.Sublist v.all := by
    rw [h.parts];exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  obtain ⟨u,w,eq,hu,hw⟩ := List.sublist_append_iff.mp (show m.Sublist (v.left++v.right) from sub)
  have pu : ∀ z ∈ u, p z = true := fun z hz => part.1 z (hu.subset hz)
  have pw : ∀ z ∈ w, p z = false := fun z hz => part.2 z (hw.subset hz)
  simp [eq,List.filter_eq_self.mpr pu,List.filter_eq_nil_iff.mpr
    (show ∀ z ∈ w, ¬ p z = true from fun z hz => by simp [pw z hz]),
    List.filter_eq_self.mpr (show ∀ z ∈ w, otherSide p z = true from
      fun z hz => by simp [otherSide,pw z hz]),List.filter_eq_nil_iff.mpr
    (show ∀ z ∈ u, ¬otherSide p z = true from fun z hz => by simp [otherSide,pu z hz])]

theorem realParts (h : Pieces v p g m) :
    Partition p (m.filter p) (m.filter (otherSide p)) ∧
    (m.filter p).length ≤ v.left.length ∧ (m.filter (otherSide p)).length ≤ v.right.length := by
  refine ⟨⟨fun _ hv => (List.mem_filter.mp hv).2,fun z hz => ?_⟩,?_,?_⟩
  · simpa [otherSide] using (List.mem_filter.mp hz).2
  · rw [h.1.parts];simp;omega
  rw [h.2.1.parts];simp;omega

end DCH.Unified.Merger.ColumnRay.Exact
