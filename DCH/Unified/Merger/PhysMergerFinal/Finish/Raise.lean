module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SingleTip
import Mathlib.Tactic

/-! Shorten an effective cut in place by raising one end to a formerly
covered vertex. The resulting segment has a smaller extent, is still
local, and cannot overlap another old cut. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


namespace Shorten
open Set
variable {S T : Finset Point} {H : Finset Shortcut} {k j : Shortcut} {x : ℝ}

/-- The new endpoints are current raw vertices on or above the old line. -/
structure Raised (T : Finset Point) (k j : Shortcut) : Prop where
  west : j.left ∈ upperVertices T
  east : j.right ∈ upperVertices T
  lo : k.height j.left.1 ≤ j.left.2
  hi : k.height j.right.1 ≤ j.right.2

theorem leftHeight (k : Shortcut) : k.height k.left.1 = k.left.2 := by simp [Shortcut.height]

theorem rightHeight (k : Shortcut) : k.height k.right.1 = k.right.2 := by
  rw [Shortcut.height,edgeSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne')]
  ring

namespace Raised
variable (a : Raised T k j)
include a

theorem higher (m : x ∈ j.extent (upperClosure T)) : k.height x ≤ j.height x := by
  rw [j.extent_of_vertices a.west a.east] at m
  have lo : k.height j.left.1 ≤ j.height j.left.1 := a.lo.trans_eq (leftHeight j).symm
  have hi : k.height j.right.1 ≤ j.height j.right.1 := a.hi.trans_eq (rightHeight j).symm
  simp only [Shortcut.height_as_affine] at lo hi ⊢
  rcases le_total (edgeSlope k.left k.right) (edgeSlope j.left j.right) with h|h
  · linarith only [lo,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr m.1)]
  linarith only [hi,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr m.2)]

theorem smaller : j.extent (upperClosure T) ⊆ k.extent (upperClosure T) := by
  intro x m
  have le := a.higher m
  obtain ⟨y,top,h⟩ := m
  exact ⟨y,le.trans top,h⟩

theorem local_ (old : k.Local (upperClosure S) (upperClosure T)) :
    j.Local (upperClosure S) (upperClosure T) := by
  intro p mp q mq eq high
  have mem : p.1 ∈ j.extent (upperClosure T) := by
    obtain ⟨y,top,h⟩ := mq
    exact ⟨y,high.trans top,by rw [eq];exact h⟩
  have le := a.higher mem
  rcases old p mp q mq eq (le.trans high) with lt|⟨below,touch⟩
  · exact Or.inl (lt.trans_le le)
  exact Or.inr ⟨below.trans le,(touch.trans_le le).antisymm high⟩

theorem strict (old : k.Local (upperClosure S) (upperClosure T))
    (active : j.effective T) : StrictLocal j S T :=
  DisjointCoreCreate.Cuts.strictLocal_of_vertices a.west a.east active (a.local_ old)

theorem separate (apart : (H : Set Shortcut).PairwiseDisjoint
    (fun q => q.extent (upperClosure T))) (m : k ∈ H) :
    ((insert j (H.erase k) : Finset Shortcut) : Set Shortcut).PairwiseDisjoint
      (fun q => q.extent (upperClosure T)) := by
  intro x mx y my diff
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_erase] at mx my
  rcases mx with rfl|⟨ne,mem⟩ <;> rcases my with rfl|⟨ne',mem'⟩
  · contradiction
  · exact (apart m mem' ne'.symm).mono_left a.smaller
  · exact (apart mem m ne).mono_right a.smaller
  exact apart mem mem' diff

end Raised
end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish
