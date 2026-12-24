module

public import DCH.Hull.ChartSlotGroveActivated
import Mathlib.Tactic

/-! Fresh report points cannot alias active handles. Their packet remains readable after the two linking traversals. -/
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
variable {D : JoinDelete.Physical.Directory} {s t : Local}
    {m : Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}


theorem packet_active (pkt : Packet D h L w) (fresh : ∀q∈L,q∉I.points)
    (store : Stored D dir l r A B I loc (publicFields h I loc)) :
    Packet D (publicFields h I loc) L w := by
  obtain ⟨cells,hd,ch,names,bases⟩ := pkt.contents
  refine ⟨cells,hd,?_,names,bases⟩
  have clear : ∀c∈cells,c.point∉I.points :=
    fun c hc => fresh _ (by rw [←names];exact List.mem_map_of_mem hc)
  clear hd names bases
  induction cells with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨row,lk,first,next,⟨pt,at_,x,y⟩,tail⟩ := ch
    have base : c.base∉I.visible.map loc := by
      intro hit
      obtain ⟨q,hq,id⟩ := List.mem_map.mp hit
      have primary := (store.1.point hq).1
      rw [id,PaperReplace.public_frame _ _ _ _ _ (.inr (by decide))] at primary
      simp [FingerTree.Code.read,at_,x] at primary
    have alive := protect at_ base
    have shell : c.addr∉I.visible.map loc := by
      intro hit
      obtain ⟨q,hq,id⟩ := List.mem_map.mp hit
      obtain ⟨primary,record,addr,xq,yq⟩ := store.1.point hq
      rw [id,PaperReplace.public_frame _ _ _ _ _ (.inr (by decide))] at primary
      have eq : c.base=D.base q := by simpa [FingerTree.Code.read,lk,first] using primary
      rw [←eq,alive] at addr
      obtain rfl := Option.some.inj addr
      have same : c.point=q := Prod.ext
        (Word.scalar.inj (x.symm.trans xq)) (Word.scalar.inj (y.symm.trans yq))
      exact clear c (.head _) (same.symm ▸ upperVertices_subset _ (mem_upperChain.mp hq))
    exact ⟨row,protect lk shell,first,next,⟨pt,alive,x,y⟩,ih tail (fun z hz => clear _ (.tail _ hz))⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
