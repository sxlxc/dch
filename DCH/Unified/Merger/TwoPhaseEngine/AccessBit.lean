module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessProgram
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Access
open PointerMachine HeapFrame DCH.Merger DisjointCore DCH.Merger.Physical.BridgeCode PerturbCmp
open TieBookWrapper (Heap Row Split)
open scoped Classical

open CertRefine Shadow
open Color (port)
open FingerTree24Mut (Step)

theorem runBit_runs {s : Color.State} {v : Loc} {n : Option Loc} {l : Option Line}
    {i} {high : Bool} {c : Fin 32} (d : Fin 32)
    (cur : s.reg (port 1) = .ptr i) (pay : Splitter.Points s.heap (.ptr i) (.ptr v.cache))
    (face : Facing s.heap high v n) (ptr : s.reg (port c) = lineWord l)
    (live : ∀ a ∈ l, Stored s.heap a) :
    ∃ t, (runBit high c d).Runs s t ((program high).cost+6) s.size ∧ t.heap = s.heap ∧
      t.reg (port d) = Splitter.bitWord (value high v n l) ∧
      ∀ j, j ≠ d → t.reg (port j) = s.reg (port j) := by
  let u := (s.put (embed 12) (.ptr i)).put (embed 13) (lineWord l)
  have prep : ((prepare c).toRoutine (port 0)).Runs s u 3 s.size := by
    apply (Step.sound _ _ ?_).1
    simp [prepare,Step.seqList,Step.exec,Store.put,u,cur,ptr,apart]
  let w := RegisterMap.gather embed u
  have wc : w.reg 12 = .ptr i := by
    simp +decide [w,RegisterMap.gather,u,Store.put]
  have wp : w.reg 13 = lineWord l := by simp [w,RegisterMap.gather,u,Store.put]
  obtain ⟨t,go,h,out⟩ := Access.program_exec wc pay face wp live
  have call := RegisterMap.runs _ embed u.reg (Script.sound _ 8 go).1
  unfold w at call
  rw [RegisterMap.store_gather] at call
  let z := RegisterMap.store embed u.reg t
  let y := z.put (port d) (z.reg (embed 14))
  have done_ : ((Step.copy (embed 14) (port d)).toRoutine (port 0)).Runs z y 1 z.size :=
    (Step.sound _ _ rfl).1
  have sz : z.size = s.size := congrArg (fun r : Rows 10 => r.keys.card) h
  have su : (RegisterMap.gather embed u).size = s.size := rfl
  refine ⟨y,(Routine.seq_runs (port 0) prep (Routine.seq_runs (port 0) call done_)).mono
    (by omega) (by rw [su,sz];simp),h,?_,?_⟩
  · simp [y,Store.put,z,RegisterMap.store,out,Splitter.bitWord,bit]
  intro j hj
  have ne : port j ≠ port d := by simpa [port] using hj
  simp only [y,Store.put,Function.update_of_ne ne,z,RegisterMap.store,
    RegisterMap.outside embed u.reg t.reg (fun i => (apart j i).symm)]
  simp [u,Store.put,apart]

end DCH.Unified.Merger.TwoPhaseEngine.Access
