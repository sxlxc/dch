module
public import DCH.Unified.Merger.DisjointCoreCreate.CutRun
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

open MergerBands
open MergerInit.Family (v0 b0 cut)
open MergerInit (initialBands Piles)
namespace Bands

def cutTime (I : Inputs) (b : Bool) := ((window I b).size+1)*Renew.localRate+10

variable {s : Bank} {I : Inputs} {b : Bool} {f : Heap}

theorem cutCode_runs (legal : I.Legal) (input : InputsAt I s)
    (records : Gaps.Records s.heap (slot s 13) (initialBands I b)) :
    ∃ t, (cutCode b).Runs s t (cutTime I b) (s.size+4*(window I b).size) ∧
      Fresh I b s.heap t.heap (slot t 15) ∧ Keeps s t 15 := by
  let u := s.put (bankMap v0) (slot s (src (!b)))
  let v := u.put (bankMap b0) (slot s 13)
  let g := RegisterMap.gather bankMap v
  have eq : u.reg (pin 13) = slot s 13 := by
    simp only [u,Store.put,slot,Function.update_of_ne (bankApart 13 v0).symm]
  have one : (rCopy (F:=10) (pin (src (!b))) (bankMap v0)).Runs s u 1 s.size := rCopy_runs ..
  have two : (rCopy (F:=10) (pin 13) (bankMap b0)).Runs u v 1 s.size := by
    have go := rCopy_runs u (pin 13) (bankMap b0)
    rw [eq] at go;exact go
  have zero : g.reg v0 = slot s (src (!b)) := by
    have ne : v0 ≠ b0 := fun e => (by decide : 0 ≠ 32) (congrArg (@Fin.val Renew.Regs) e)
    simp only [g,RegisterMap.gather,Function.comp_apply,v,u,Store.put,Function.update_of_ne (bankMap.injective.ne ne),Function.update_self]
  have bd : g.reg b0 = slot s 13 := by simp only [g,RegisterMap.gather,Function.comp_apply,v,Store.put,Function.update_self]
  have l : Renew.Cursor g.heap (g.reg v0) (MergerInit.source I (!b)) := by
    rw [zero];exact sourceAt input _
  have r : Gaps.Records g.heap (g.reg b0) (initialBands I b) := by rw [bd];exact records
  obtain ⟨y,run,out⟩ := run_direction legal l r
  have go := RegisterMap.runs _ bankMap v.reg run
  unfold g at go
  rw [RegisterMap.store_gather] at go
  let z := RegisterMap.store bankMap v.reg y
  have end_ := rCopy_runs z (bankMap cut) (pin 15)
  have hp : z.size ≤ s.size+4*(window I b).size := go.output_size
  have sz : (RegisterMap.gather bankMap v).size = s.size := rfl
  have ptr : slot (z.put (pin 15) (z.reg (bankMap cut))) 15 = y.reg cut :=
    by simp only [slot,Store.put];exact RegisterMap.inside bankMap v.reg y.reg cut
  refine ⟨_,(Routine.seq_runs _ one (Routine.seq_runs _ two (Routine.seq_runs _ go end_))).mono
    (by unfold cutTime;omega) (by omega),?_,?_⟩
  · rw [ptr];exact out
  intro i hi
  have ne : pin i ≠ pin 15 := by
    intro e;have h := congrArg Fin.val e;change i.val = 15 at h;omega
  exact (Function.update_of_ne ne ..).trans ((RegisterMap.outside bankMap v.reg y.reg
    (bankApart i)).trans ((Function.update_of_ne (bankApart i b0).symm ..).trans
      (Function.update_of_ne (bankApart i v0).symm ..)))

def generate (b : Bool) : Code := .seq (pin 8) (stage b) (cutCode b)

structure Generated (I : Inputs) (b : Bool) (f : Heap) (t : Bank) : Prop where
  piles : Piles f t.heap ((slot t 15,2)::tempHeads t)
  records : Gaps.Records t.heap (slot t 13) (initialBands I b)
  markers : MergerInit.Selection.Candidates t.heap (slot t 11) (MergerInit.Ray.stream I b)
  cuts : ∃ ads, SymbolicCreate.SymShortcutList t.heap (slot t 15) (cutPlan I (!b)) ads

theorem generate_runs (legal : I.Legal) (input : InputsAt I s) (b : Bool) :
    ∃ t, (generate b).Runs s t (stageTime I b+1+cutTime I b)
      (s.size+space I b+4*(window I b).size) ∧ Generated I b s.heap t ∧ Keeps s t 9 := by
  obtain ⟨u,one,st,k⟩ := stage_runs input b
  obtain ⟨t,two,fresh,keep⟩ := cutCode_runs legal (retain input st.piles.inc k (by decide)) st.records
  obtain ⟨a,ids,split,_,_,list,_,chain⟩ := fresh.rows
  have sz := one.output_size
  have sub : SymbolicCreate.HeapSub u.heap t.heap := by
    rw [split.eq];exact fun _ _ => TieBookWrapper.rightRead split.sep
  refine ⟨t,(Routine.seq_runs _ one two).mono le_rfl (by omega),⟨?_,?_,?_,ids,list⟩,
    fun i h => (keep i (by omega)).trans (k i h)⟩
  · have eq : tempHeads t = tempHeads u := by
      simp only [tempHeads,MergerInit.heads,temps,List.map_cons,List.map_nil]
      rw [keep 13 (by decide),keep 14 (by decide),keep 11 (by decide),keep 12 (by decide),
        keep 9 (by decide),keep 10 (by decide)]
    rw [eq,split.eq];exact .cons split.sep chain st.piles
  · rw [keep 13 (by decide)];exact st.records.mono sub
  rw [keep 11 (by decide)];exact MergerInit.candidates_mono st.markers sub

end Bands

end DCH.Unified.Merger.DisjointCoreCreate
