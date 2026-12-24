module

public import DCH.Hull.ChartSlotCompanionLaunch
import Mathlib.Tactic

/-! Resume or close a packed execution, with a cumulative clock inequality across calls. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

open Reserve (Sealed high)
open Protection (Guard data)
variable {tm time peak used quota : ℕ} {a c : Raw R} {s u : Wide R}
  {m n : Reserve9.Host R} {P : Code R} {f g : Names}

variable {e t : Packed R} {back : Names} {frame area : Rows 6} {mate : ℕ → ℕ}

open Merger.Physical (Extends)
variable (st : Open h a tm used e area frame k mate)

include st in
theorem resume_runs (go : P.Runs a c time peak) :
    ∃t w K next charge,(resume P).Runs e t (7*(27*charge)) (e.size+2*charge) ∧
      Start t w frame K next ∧ Kept k area mate K w next ∧
      used+charge≤44*(tm+time)+9 ∧
      Nonempty (Open h c (tm+time) (used+charge) t w frame K next) := by
  obtain ⟨u,n,j,g,K,ys,run,hold⟩ := next_runs st.internal go
  obtain ⟨t,w,out,J,next,sim,after,kept,image,fields,fixed⟩ :=
    st.translated (growing_program _) run
  exact ⟨t,w,J,next,j,sim.mono le_rfl (by omega),after,kept,hold.raw.paid,
    ⟨u,g,n,K,_,ys,out,hold,image,fields,fixed⟩⟩

include st in
theorem finish_runs (go : P.Runs a c time peak) :
    ∃t w K next f J charge,(finish P).Runs e t (7*(27*charge+16*(used+charge)+8))
        (e.size+2*charge) ∧
      Start t w frame K next ∧ Kept k area mate K w next ∧ used+charge≤44*(tm+time)+9 ∧
      Extends J K ∧ Embeds f ∅ c.heap J ∧ (∀i∈h.keys,f i=i) ∧
      (∀i,t.reg (Lift.reg (pin i))=word f (c.reg i)) := by
  obtain ⟨u,j,g,run,paid,old,ports,rows⟩ := last_runs st.internal go
  obtain ⟨t,w,out,J,next,sim,after,kept,image,fields,fixed⟩ :=
    st.translated (last_growing P) run
  have copy : ∀i v,c.heap.lookup i=some v →
      J.lookup ((g.trans out) i)=some (HeapFrame.row (g.trans out) v) := by
    intro i v rd
    have ren : HeapFrame.row (g.trans out) v=HeapFrame.row out (HeapFrame.row g v) :=
      funext (fun j => word_trans ..)
    rw [ren]
    exact image.localRow _ _ (rows _ _ rd)
  obtain ⟨L,sub,emb⟩ := extract _ copy
  refine ⟨t,w,J,next,g.trans out,L,j,sim.mono le_rfl (by omega),after,kept,paid,
    sub,emb,fun i hi => (congrArg out (old _ hi)).trans (fixed _ hi),?_⟩
  intro i
  rw [fields.ports,row_apply,ports,word_trans]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
