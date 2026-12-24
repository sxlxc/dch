module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepackBank
import Mathlib.Tactic

/-! Keep both adjacent locators available across publication and run the final encoding scan. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

variable {D : ℕ → Prop} {q p w : Word}


namespace Repack
open DCH.JoinDelete.Physical (Directory)
open SpineBack (Output)
variable {P : Invariant} {E : Directory} {k k' : ℕ} {J : Inputs} {G : Finset Point}
  {flip side : Bool} {z : Point} {L : List Point} {m out : Start.Memory} {u' : Name}
  {job : Start.Work root I J K G u side flip z L h f m out}
  {R : ℕ} (room : R_core ≤ R)

theorem retain (entry : Shallow P E root I K u k h job.x z)
    {full : Heap} (sp : Split full h f) :
    ∃ row, full.lookup (u z) = some row ∧ row 3 = .ptr job.lo.addr ∧
      row 1 = .ptr job.hi.addr := by
  obtain ⟨_,_,past⟩ := job.post.slab
  obtain ⟨_,funded,prior⟩ := entry.prior
  have old := prior past.near past.pivot
  obtain ⟨_,_,span⟩ := past.near.span
  obtain ⟨row,rd,left,right,_⟩ := pivot_row funded.layout span
  rw [←past.pivot]
  exact ⟨_,sp.read (old.read rd),(compress_other (by decide)).trans left,
    (compress_other (by decide)).trans right⟩

theorem restore_runs (entry : Shallow P E root I K u k h job.x z)
    (pend : Pending P E root J G u' k' g x D) (data : MaskData job x D)
    (tags : P.holds x J G → TaggedCuts x)
    (y : Store R 10) (top : y.reg (peelPorts room 9) = .ptr root)
    (ret : Output flip E I J G z u' y.heap g f (y.reg (peelPorts room 0))) :
    ∃ t a, (restore room).Runs (y.extend (save job.lo job.hi)) t (26*job.vs.length+70) y.size ∧
      t.reg (place room 9) = .ptr root ∧ Stored P E root J G u' k' a ∧
      Output flip E I J G z u' t.heap a f (t.reg (place room 0)) := by
  let v := y.extend (save job.lo job.hi)
  let m := RegisterMap.gather (ports room) v
  obtain ⟨result,top',left,right⟩ := old_regs room y job.lo job.hi
  obtain ⟨z',a,run,into,stored,ans,_⟩ := after (s:=m) entry pend data tags
    (by rw [show m.reg 0 = _ from result];exact ret) left right
  have lifted := RegisterMap.runs localCode (ports room) v.reg run
  rw [RegisterMap.store_gather] at lifted
  let t := RegisterMap.store (ports room) v.reg z'
  have reg (i : Fin 16) : t.reg (ports room i) = z'.reg i := RegisterMap.inside ..
  refine ⟨t,a,lifted,(reg 9).trans (into.2.trans (top'.trans top)),stored,?_⟩
  rw [show t.reg (place room 0) = _ from reg 0]
  exact ans

end Repack

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
