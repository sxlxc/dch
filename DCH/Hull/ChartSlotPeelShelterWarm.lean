module

public import DCH.Hull.ChartSlotGroveIndexIssued
import Mathlib.Tactic

/-! The public links, visible flags and bridge marks of a resident merger are fixed by initialization. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete.Physical.ExtractorMove (Local)
open Merger.Physical.SharedHandle.Alignment (locate Item)
open Merger.Physical.SharedHandle.Creation (Ready)
open JoinDelete.Physical.ForkPath (Packet)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
variable {D : JoinDelete.Physical.Directory} {s t : Store 16 9}
    {m : FingerTree.Code.Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}


variable {P Q Y : List Cell} {first : Word}


theorem sameBridge (a : Incoming h I loc) (b : Incoming k I loc) (hp : p∈I.visible) :
    FingerTree.Code.read h (loc p) 5=FingerTree.Code.read k (loc p) 5 := by
  obtain ⟨x,hx,lhs⟩ := a p hp
  obtain ⟨y,hy,rhs⟩ := b p hp
  have eq : x=y := by
    have agree (q : Point) := (lhs q).trans (rhs q).symm
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some q => cases (agree q).mpr rfl
    | some q => exact ((agree q).mp rfl).symm
  rw [hx,hy,eq]

theorem public_current (source : Merger.Physical.SharedHandle.Creation.Ready m I dir l r A B es)
    (near : Doubly m.heap (I.visible.map (locate es)))
    (bridges : Incoming m.heap I (locate es)) :
    publicFields m.heap I (locate es)=m.heap := by
  let loc := locate es
  have mem (q) (hq : q∈I.visible) := points_of_ready source (upperVertices_subset _ (mem_upperChain.mp hq))
  have distinct : I.visible.Nodup := (upperChain_increasing I.points).imp (fun h e => h.ne (congrArg Prod.fst e))
  have unique := distinct.map_on (f:=loc) fun x hx y hy => source.indexed.uniqueHandle _ (mem x hx) _ (mem y hy)
  have live (a) (ha : a∈I.visible.map loc) : a∈m.heap.keys := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    exact SharedHandle.Retained.read_live (source.indexed.refs _ (mem _ hq)).2.2.1
  obtain ⟨dbl,mark⟩ := stitch_initial m.heap _ unique live
  have inc : Incoming (publicFields m.heap I loc) I loc := marks_incoming unique
    (fun q h => by simpa only [edits_keys] using live _ (List.mem_map_of_mem h))
  apply Finmap.ext_lookup
  intro a
  by_cases seen : a∈I.visible.map loc
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp seen
    have flag : FingerTree.Code.read m.heap (loc q) 2=some (.ptr (loc q)) := by
      simpa only [ite_eq_left hq] using (source.indexed.refs _ (mem _ hq)).2.2.2
    obtain ⟨row,rd,_⟩ := fetch flag
    rw [rd]
    apply SharedHandle.Creation.lookup_of_fields
    intro f
    suffices FingerTree.Code.read (publicFields m.heap I loc) (loc q) f=
        FingerTree.Code.read m.heap (loc q) f by simpa [FingerTree.Code.read,rd] using this
    obtain ⟨pre,post,cut⟩ := List.append_of_mem seen
    have lhs : Doubly m.heap (pre++loc q::post) := cut ▸ near
    have rhs : Doubly (applyEdits m.heap (stitch none none (I.visible.map loc))) (pre++loc q::post) := by
      rw [←cut];exact dbl
    by_cases inside : f∈([1,2,5,6] : List (Fin 9))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl|rfl|rfl|rfl
      · exact (mark_frame _ _ _ _ _ _ _ (.inr (by decide))).trans
          (rhs.guards.1.trans lhs.guards.1.symm)
      · exact (mark_frame _ _ _ _ _ _ _ (.inr (by decide))).trans ((mark _ seen).trans flag.symm)
      · exact sameBridge inc bridges hq
      · exact (mark_frame _ _ _ _ _ _ _ (.inr (by decide))).trans
          (rhs.guards.2.trans lhs.guards.2.symm)
    exact PaperReplace.public_frame _ _ _ _ _ (.inr inside)
  cases hit : m.heap.lookup a with
  | some row => exact protect hit seen
  | none =>
    have outside := PaperReplace.public_frame m.heap I loc a 0 (.inl seen)
    change (publicFields m.heap I loc).lookup a=none
    cases h : (publicFields m.heap I loc).lookup a with
    | none => rfl
    | some row => simp [FingerTree.Code.read,hit,h] at outside

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
