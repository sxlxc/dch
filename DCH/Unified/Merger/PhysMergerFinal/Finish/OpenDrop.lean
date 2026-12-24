module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenReceipt
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenCombined
public import DCH.Unified.Merger.PhysMergerFinal.Border.Mounted
public import DCH.Unified.Merger.TwoPhaseEngine.SplitRegion
import Mathlib.Tactic

/-! Release the four internal descriptors of two joined arcs. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.EnclosedSpan.SweepEdges.MachineArc
open PointerMachine HeapFrame DisjointCore TwoPhaseEngine
open TieBookWrapper (Heap)
open FingerTree24Mut (Step)
open scoped Classical

variable {x w guard other : SiteData} {g base : Heap} {inv : Signals} {ln rn : Line}

theorem joint_perm (x w : SiteData) :
    (pairIds x ++ pairIds w).Perm (allocation x w ++ (desc x.hi ++ desc w.lo)) := by
  have left : (pairIds x).Perm (part false x ++ desc x.hi) :=
    (ids_perm x).trans (List.perm_append_comm.trans (by rw [←List.append_assoc];rfl))
  have right : (pairIds w).Perm (part true w ++ desc w.lo) := by
    refine (ids_perm w).trans (List.perm_append_comm.trans ?_)
    change (w.storage.keys.toList ++ (desc w.lo ++ desc w.hi)).Perm
      (w.storage.keys.toList ++ desc w.hi ++ desc w.lo)
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left _
  refine (left.append right).trans (List.Perm.trans ?_
    ((allocation_perm x w).symm.append_right (desc x.hi ++ desc w.lo)))
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁:=desc x.hi) (l₂:=part true w)).append_right
      (desc w.lo)).append_left (part false x))

def releaseFour : Step 52 10 := Step.seqList [
  .free (takeBank false 3), .free (takeBank false 10),
  .free (takeBank true 2), .free (takeBank true 10)]

def dropJoint : Routine 52 10 := releaseFour.toRoutine 51

private theorem pop {i : Fin 52} {j : ℕ} {is : List ℕ}
    (eq : inv i = .ptr j) (r : Region g base (j::is)) :
    (Step.free i).exec (⟨inv,g⟩ : Store 52 10) = some ⟨inv,g.erase j⟩ :=
  Step.exec_free i eq ((r.domain j).mpr (.inl List.mem_cons_self))

theorem dropJoint_runs (left : held inv false x guard ln) (right : held inv true w other rn)
    (hi : x.hi.line = some ln) (lo : w.lo.line = some rn)
    (part : Region g base (desc x.hi ++ desc w.lo)) :
    dropJoint.Runs ⟨inv,g⟩ ⟨inv,base⟩ 7 g.keys.card := by
  simp only [desc,hi,lo,Option.map_some,Option.toList_some,List.cons_append,List.nil_append] at part
  have a : inv (takeBank false 3) = .ptr x.hi.addr := left _
  have b : inv (takeBank false 10) = .ptr ln.addr := left _
  have c : inv (takeBank true 2) = .ptr w.lo.addr := right _
  have d : inv (takeBank true 10) = .ptr rn.addr := right _
  have ok : releaseFour.exec (⟨inv,g⟩ : Store 52 10) = some ⟨inv,base⟩ := by
    have done := Step.exec_seq (pop a part) (Step.exec_seq (pop b part.erase)
      (Step.exec_seq (pop c part.erase.erase) (pop d part.erase.erase.erase)))
    rw [Border.empty_frame part.erase.erase.erase.erase] at done
    exact done
  exact (Step.sound releaseFour 51 ok).1

end DCH.Unified.Merger.PhysMergerFinal.Finish.EnclosedSpan.SweepEdges.MachineArc
