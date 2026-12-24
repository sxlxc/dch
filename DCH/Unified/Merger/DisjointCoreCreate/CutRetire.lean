module
public import DCH.Unified.Merger.DisjointCoreCreate.CutBoth
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (volume)
open Bands (slot)
namespace Cuts

def releaseAt (i : Bands.Port) := Bands.call (lift (cutDestructor 13).code) i i
def retire : Bands.Code := .seq (Bands.pin 8) (releaseAt 7) (releaseAt 6)

variable {s t : Bank} {I : Inputs} {x : Data}

theorem releaseAt_runs {g f : Heap} {cs : List Cut} {i : Bands.Port}
    (sp : TieBookWrapper.Split t.heap g f) (a : Tape g (slot t i) cs) :
    ∃ v, (releaseAt i).Runs t v (36*(1+3*cs.length)+4) t.size ∧ v.heap = f ∧
      ∀ j, slot v j = slot t j := by
  apply Bands.call_runs (Post:=fun v => v.heap = f) le_rfl
  intro y hp l _
  obtain ⟨z,go,out⟩ := (cutDestructor 13).sound y (by rw [l];exact a.owned 13) (hp.trans sp.eq) sp.sep
  have sz : y.size = t.size := by rw [Store.size,hp];rfl
  rw [sz,a.inv.count,Cut.count] at go
  exact ⟨_,bank go,out⟩

theorem Built.retire_runs (a : Built s t x I) :
    ∃ v, retire.Runs t v (864*volume I+81) t.size ∧ v.heap = s.heap ∧
      ∀ i : Bands.Port, slot v i = slot t i := by
  obtain ⟨y,left,right⟩ := a.copies
  obtain ⟨g,l,first_,lo,eq,_⟩ := left.rows
  obtain ⟨k,r,last,hi,eq',_⟩ := right.rows
  obtain ⟨u,one,hp,keep⟩ := releaseAt_runs last hi
  rw [← hp] at first_
  rw [← keep 6] at lo
  obtain ⟨v,two,out,save⟩ := releaseAt_runs first_ lo
  refine ⟨_,(Routine.seq_runs _ one two).mono ?_ (max_le le_rfl one.output_size),out,
    fun i => (save i).trans (keep i)⟩
  · have len (b : Bool) : (cutPlan I b).length ≤ (MergerInit.source I b).length := by
      have le := (order (gaps I (!b)) (MergerInit.source I b)).length_le
      have ineq (cs : List SymbolicCreate.SymShortcut) : cs.length ≤ (cs.flatMap ends).length := by
        induction cs with
        | nil => exact le_rfl
        | cons c cs ih => simp only [List.flatMap_cons,ends,List.length_append,List.length_cons,
            List.length_nil];omega
      exact (ineq _).trans le
    have ll := len false
    have rr := len true
    rw [← eq,List.length_map] at ll
    rw [← eq',List.length_map] at rr
    simp [MergerInit.source,west,east,wrap] at ll rr
    unfold volume;omega

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
