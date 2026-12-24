module

public import DCH.Hull.ChartSlotCompanionPacked
public import DCH.JoinDelete.ExtractorMarker
import Mathlib.Tactic

/-! A packet and detached locator on the active packed heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

open Merger.Physical JoinDelete.Physical.ForkPath
variable {D : JoinDelete.Physical.Directory} {ps : List Point} {p : Point}
  {J : Rows 9} {g : Names}

theorem packet (image : Embeds g ∅ h J) (sub : Extends J k)
    (out : Packet D h ps w) : Packet (directory g D) k ps (word g w) := by
  obtain ⟨cs,rfl,thread,points,bases⟩ := out.contents
  refine ⟨cs.map (moved g),?_,sub.chain (renamed_chain image thread),?_,?_⟩
  · cases cs <;> rfl
  · rw [List.map_map];exact points
  · intro c hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    exact congrArg g (bases _ hx)

theorem detached (image : Embeds g ∅ h J) (sub : Extends J k)
    (out : Detached D h p i) : Detached (directory g D) k p (g i) := by
  apply Detached.extend _ sub
  obtain ⟨⟨rd,r,lk,x,y⟩,nil⟩ := out
  refine ⟨⟨renamed_read image rd,_,image.localRow _ _ lk,?_,?_⟩,renamed_read image nil⟩
  · rw [row_apply,x];rfl
  · rw [row_apply,y];rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
