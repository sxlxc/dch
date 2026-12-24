module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutReplay
import Mathlib.Tactic

/-! The retired and scratch partitions are unique for a given plan:
the two deallocation programs compute their complements. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Row Split Mem)
open BackChain Retiring RenewPrep
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Replay
variable {h g f a b : Heap} {i : ℕ} {vs : List Loc} {p : Slab.Plan}
  {j : Fin 10} {d : Bool} {m : Mem}


private theorem result_eq {R : ℕ} {code : Routine R 10} {s t u : Store R 10}
    {a b c d : ℕ} (one : code.Runs s t a b) (two : code.Runs s u c d) :
    t.heap = u.heap := by
  obtain ⟨_,eq₁,c₁,_,_⟩ := one.call
  obtain ⟨_,eq₂,c₂,_,_⟩ := two.call
  exact congrArg Store.heap (eq₁.symm.trans ((congrArg _ (c₁.unique c₂).1).trans eq₂))

theorem unique (left : Slab.Ready p h f) (right : Slab.Ready p h g) : f = g := by
  obtain ⟨u,fr,cs,sp,names,stock,linked,pts,one⟩ := left.retire
  obtain ⟨v,gr,ds,sq,labels,inv,chain,defs,two⟩ := right.retire
  let s : Store 8 10 := ⟨fun _ => front p.old,h⟩
  have x := linked.owns 5 pts (fun _ _ => id) stock
  have y := chain.owns 5 defs (fun _ _ => id) inv
  rw [names] at x
  rw [labels] at y
  obtain ⟨_,xrun,xend⟩ := (cutDestructor 5).sound s x sp.eq sp.sep
  obtain ⟨_,yrun,yend⟩ := (cutDestructor 5).sound s y sq.eq sq.sep
  have eq := xend.symm.trans ((result_eq xrun yrun).trans yend)
  rw [←eq] at two
  obtain ⟨_,part₁,sep₁,_,blocks₁⟩ := one.scratch
  obtain ⟨_,part₂,sep₂,_,blocks₂⟩ := two.scratch
  let t : Renew.Machine := ⟨p.d,p.slice fr⟩
  obtain ⟨_,arun,aend,_⟩ := Renew.release_runs t blocks₁ part₁ sep₁ (fun _ _ => rfl)
  obtain ⟨_,brun,bend,_⟩ := Renew.release_runs t blocks₂ part₂ sep₂ (fun _ _ => rfl)
  exact aend.symm.trans ((result_eq arun brun).trans bend)

end Replay
end DCH.Unified.Merger.PhysMergerFinal.Finish
