module

import all DCH.JoinDelete.JoinVisibility
public import DCH.JoinDelete.ExtractorRouteBeacon
import Mathlib.Tactic

/-! Reuse the clear loop of the visibility program as a separately callable routine. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.JoinVisibility
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger.Physical
open scoped Classical

/-- Enter at the second clear loop. Register 7 is null, so the final
positive loop takes just its terminating test. -/
def darken : Routine 10 9 := ⟨_,entry blocks 4,instruction blocks⟩

theorem darken_runs (src : Store 10 9) (xs : List Cell) (hd : src.reg 0=head xs)
    (null : src.reg 1=.nil) (stop : src.reg 7=.nil) (chain : Chain src.heap 1 xs) :
    ∃dst,darken.Runs src dst (5*xs.length+4) src.size ∧ dst.heap.keys=src.heap.keys ∧
      ∀i,dst.heap.lookup i=if i∈xs.map Cell.base then
        (src.heap.lookup i).map (fun row => Function.update row 4 .nil) else src.heap.lookup i := by
  let m : Memory := ⟨src.reg,src.heap⟩
  obtain ⟨a,go,ha,na,_,ma⟩ := scan 4 5 6 false rfl rfl xs m hd null chain
  let b : Memory := ⟨Function.update a.regs 0 (a.regs 7),a.heap⟩
  have j := block blocks (b:=6) (dst:=7) (m:=a) (n:=b) rfl rfl
  have test := block blocks (b:=7) (dst:=9) (m:=b) (n:=b) rfl (by
    simp [blocks,Jump.target,b,ma,na,m,stop])
  have keys : a.heap.keys=src.heap.keys := ha ▸ sweep_keys ..
  have full := (go.then_ j).then_ test
  refine ⟨⟨b.regs,b.heap⟩,⟨_,?_,full.weaken ?_ ?_⟩,keys,?_⟩
  · change instruction blocks (entry blocks 9)=.halt
    exact halt blocks (b:=9) rfl rfl b
  · simp [blocks]
  · simp [blocks,b,Op.allocations,keys,m,Store.size]
  · intro i
    change a.heap.lookup i=_
    rw [ha]
    exact sweep_lookup false m.heap xs i

end DCH.JoinDelete.Physical.JoinVisibility
