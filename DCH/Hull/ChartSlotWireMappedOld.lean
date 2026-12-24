module

public import DCH.Hull.ChartSlotWireMappedImage
import Mathlib.Tactic

/-! Specialization to creation above two existing child roots. Every old occurrence and coordinate base keeps its address. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Descent (Protected)
open Merger.Physical (Cell)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {base node : ℕ} {rows : List ℕ}


open Merger.Physical.SharedHandle
open Merger.Physical.SharedHandle.Alignment
open Merger.Physical.SharedHandle.Creation (headers markWord)
open Lift (moved renamed_read renamed_thread)
variable {g : Names} {es : List Item} {I : Merger.Inputs} {p : Point}
  {regs : FingerTree.Code.Registers}

variable {e : JoinDelete.Physical.Directory} {w : Word}

theorem untouched_names (closed : Lift.Closed H) (fixed : ∀i∈H.keys,g i=i) :
    Embeds g ∅ H H := by
  constructor
  · rw [show (∅ : Rows 9).keys=∅ by ext;simp,Finset.empty_union]
    ext i
    constructor
    · intro hi;exact Finset.mem_image.mpr ⟨i,hi,fixed _ hi⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      rw [fixed _ hj];exact hj
  · simp
  · intro i r rd
    have equal : HeapFrame.row g r=r := by
      funext j
      rw [row_apply]
      cases val : r j with
      | ptr a => rw [HeapFrame.word,fixed a (closed _ _ rd j _ val)]
      | _ => rfl
    rw [equal,fixed i (Finmap.mem_of_lookup_eq_some rd)];exact rd
  · simp

theorem untouched_cells (old : Merger.Physical.Chain H 1 A) (fixed : ∀i∈H.keys,g i=i) :
    A.map (moved g)=A := by
  refine Eq.trans (List.map_congr_left (g:=id) ?_) (List.map_id _)
  intro x hx
  have live := old.live x.addr (List.mem_map_of_mem hx)
  obtain ⟨_,here,_,_⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload old hx).2
  rw [Lift.moved,fixed _ live,fixed _ (Finmap.mem_of_lookup_eq_some here)];rfl

theorem change_hull (old : JoinVisibility.HullList d H S A)
    (same : ∀p∈UpperChain S,e.base p=d.base p) :
    JoinVisibility.HullList e H S A := by
  refine ⟨old.chain,old.points,?_⟩
  intro x hx
  rw [same _ (old.points ▸ List.mem_map_of_mem hx)]
  exact old.handles x hx

noncomputable def Image.change (q : Image H K d S T A B l r child leaf root)
    (same : ∀p∈UpperChain (S∪T),e.base p=d.base p) :
    Image H K e S T A B l r child leaf root :=
  {q with lowerHull := change_hull q.lowerHull same,upperHull := change_hull q.upperHull same}


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
