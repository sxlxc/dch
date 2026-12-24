module

public import DCH.JoinDelete.Repair
import Mathlib.Tactic

/-! Logical return values and the extractor/deletion credit inequalities in §3.2. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset

theorem Rep.ordered (s : Rep) : UpperChain s.tree.stored = UpperChain s.live := by
  have eq : vertexFinset s.tree.stored = vertexFinset s.live := by
    ext p
    simp only [mem_vertexFinset,upperVertices,s.closure]
  unfold UpperChain
  rw [eq]

/-- On a hidden deletion only the live bit changes. -/
def mark (s : Rep) (p : Point) (hidden : p ∉ vertexFinset s.tree.stored) : Rep :=
  ⟨s.tree,s.live.erase p,s.valid,(erase_subset ..).trans s.present,
    fun _ hq => mem_erase.mpr ⟨fun eq => hidden (eq ▸ hq),s.visibleLive hq⟩⟩

structure Deletion where
  state : Rep
  visible : Bool
  surfaced : List Point

def delete (s : Rep) (p : Point) : Deletion :=
  if h : p ∈ vertexFinset s.tree.stored then
    let next := erase s p
    ⟨next,true,(UpperChain next.tree.stored).filter fun a => decide (a ∉ vertexFinset s.tree.stored)⟩
  else ⟨mark s p h,false,[]⟩

theorem expose_live (s : Rep) (p : Point) :
    let d := delete s p
    d.state.live = s.live.erase p ∧
    (d.visible = true ↔ p ∈ UpperChain s.live) ∧
    d.surfaced = (UpperChain (s.live.erase p)).filter (fun a => decide (a ∉ UpperChain s.live)) ∧
    (d.visible = false → d.state.tree = s.tree) := by
  have hv (q : Point) : q ∈ vertexFinset s.tree.stored ↔ q ∈ UpperChain s.live := by
    rw [← s.ordered,mem_upperChain,mem_vertexFinset]
  unfold delete
  split
  next hit =>
    refine ⟨rfl,by simp [(hv p).mp hit],?_,by simp⟩
    simp only [(erase s p).ordered,hv]
    rfl
  next hidden =>
    have same := (mark s p hidden).ordered
    change UpperChain s.tree.stored = UpperChain (s.live.erase p) at same
    have eq := s.ordered.symm.trans same
    have hn := mt (hv p).mpr hidden
    simp only [mark,hn,Bool.false_eq_true,eq.symm,true_implies,true_and,and_true]
    symm
    exact List.filter_eq_nil_iff.mpr (by simp)

def credit (leaf top : ℕ) (deleted : Bool) := if deleted then leaf-top+1 else leaf+top+1

theorem mark_credit {leaf top : ℕ} (ht : top ≤ leaf) :
    credit leaf top true + 2*top = credit leaf top false := by simp [credit]; omega

theorem join_live_credit {leaf top top' : ℕ} (h : top' ≤ top+2) :
    credit (leaf+2) top' false ≤ credit leaf top false + 4 := by simp [credit]; omega

theorem join_marked_credit (leaf top : ℕ) :
    credit (leaf+2) (top+2) true = credit leaf top true := by simp [credit]

theorem propagate_credit {leaf old new : ℕ} (h : new ≤ old) :
    credit leaf new false + (old-new) = credit leaf old false := by simp [credit]; omega

theorem extract_credit {leaf new top : ℕ} {deleted : Bool} (hn : new ≤ leaf) (ht : top ≤ new) :
    credit new top deleted + (leaf-new) = credit leaf top deleted := by
  cases deleted <;> simp [credit] <;> omega

/-- The actual sizes of the input lists for the recreated even-level merger.
The unmatched part of the new child hull may include any newly surfaced
vertices after recursive deletion and relocation. -/
theorem extractor_rebuild_charge (C X childAfter : Finset Point) (dis : Disjoint C X)
    (hx : X ⊆ vertexFinset (C ∪ X))
    (trigger : (vertexFinset C).card+3*X.card < 2*(vertexFinset (C ∪ X)).card) :
    let P := vertexFinset C ∩ vertexFinset (C ∪ X)
    let H := vertexFinset C \ P
    (X ∪ P).card + (vertexFinset childAfter).card <
      3*P.card+(vertexFinset childAfter \ H).card := by
  dsimp only
  let V := vertexFinset (C ∪ X)
  let L := vertexFinset C
  let P := L ∩ V
  let H := L \ P
  change (X ∪ P).card+(vertexFinset childAfter).card < 3*P.card+(vertexFinset childAfter \ H).card
  obtain ⟨_,he,_⟩ := extract_relocate C X dis hx
  change X ∪ P = V at he
  have sub : P ⊆ C := fun p hp => upperVertices_subset _ (mem_vertexFinset.mp (mem_inter.mp hp).1)
  have sep : Disjoint X P := dis.symm.mono_right sub
  have eq₁ : (X ∪ P).card = X.card+P.card := card_union_of_disjoint sep
  have eq₂ : V.card = X.card+P.card := he ▸ eq₁
  have hp : P ⊆ L := inter_subset_left
  have hc := card_le_card hp
  have eq₃ : H.card = L.card-P.card := card_sdiff_of_subset hp
  have decomp := card_sdiff_add_card_inter (vertexFinset childAfter) H
  have hle := card_le_card (inter_subset_right : vertexFinset childAfter ∩ H ⊆ H)
  change L.card+3*X.card < 2*V.card at trigger
  omega

end DCH.JoinDelete
