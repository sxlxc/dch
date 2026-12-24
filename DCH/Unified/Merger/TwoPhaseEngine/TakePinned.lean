module
public import DCH.Unified.Merger.TwoPhaseEngine.ShootCovered
public import DCH.Unified.Merger.TwoPhaseEngine.TraceCharge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


namespace Second.Pinned
open Fusion CertRefine DCH.Unified.JoinDelete
open FingerTree24Mut (Step)

variable {s : State} {j : BandJob} {w next : Word}

private theorem read_next {u t : State} {i j : Fin R_tp} {n : ℕ} {k : Fin 10}
    {row : TieBookWrapper.Row} {step : Step R_tp 10} {v : Word}
    (ptr : u.reg i = .ptr n) (lk : u.heap.lookup n = some row) (val : row k = v)
    (more : step.exec (u.put j v) = some t) :
    (Step.seq (.read i k j) step).exec u = some t := by
  simp [Step.exec,ptr,lk,val,more]

private theorem again (s : State) (i : Fin R_tp) (a b : Word) :
    (s.put i a).put i b = s.put i b := by simp [Store.put]

theorem take_band (cur : s.reg (port 0) = .ptr j.addr)
    (lk : s.heap.lookup j.addr = some (j.packed w next)) {a b : Line}
    (lo : s.heap.lookup j.lo.addr = some (boundRow j.lo))
    (hi : s.heap.lookup j.hi.addr = some (boundRow j.hi))
    (left : j.lo.line = some a) (right : j.hi.line = some b)
    (la : s.heap.lookup a.addr = some (lineRow a)) (lb : s.heap.lookup b.addr = some (lineRow b))
    (ac : Wing.Backlink s.heap a.a) (bc : Wing.Backlink s.heap b.b) :
    let u := s.put (slot (arg 9)) (.ptr j.addr)
    (takeBand.toRoutine (port 27)).Runs u (j.load s next) 23 s.size := by
  intro u
  obtain ⟨ra,ca,pa⟩ := ac
  obtain ⟨rb,cb,pb⟩ := bc
  apply (Step.sound _ _ ?_).1
  have l : boundRow j.lo .nil 2 = .ptr a.addr := by simp [boundRow,left,optPtr]
  have r : boundRow j.hi .nil 2 = .ptr b.addr := by simp [boundRow,right,optPtr]
  refine read_next (n:=j.addr) (by simp [u,Store.put,Fusion.separate,cur]) lk
    (show j.packed w next 2 = .ptr j.lo.addr from rfl) ?_
  refine read_next (n:=j.addr) (by simp [u,Store.put,Fusion.separate,cur]) lk
    (show j.packed w next 3 = .ptr j.hi.addr from rfl) ?_
  refine read_next (by simp [Store.put,slots_ne (by decide : (arg 0).val ≠ (arg 1).val)]) lo l ?_
  refine read_next (by simp [Store.put,slots_ne (by decide : (arg 1).val ≠ (arg 2).val)]) hi r ?_
  have diff := slots_ne (by decide : (arg 2).val ≠ (arg 3).val)
  refine read_next (by simp [Store.put,diff]) la (show lineRow a 0 = .ptr a.a.cache from rfl) ?_
  refine read_next (by simp [Store.put,diff.symm]) lb (show lineRow b 1 = .ptr b.b.cache from rfl) ?_
  refine read_next (by simp [Store.put,diff]) ca (show ra 6 = bracketL j.lo by
    rw [pa,bracketL,left];rfl) ?_
  refine read_next (by simp [Store.put,diff.symm]) cb (show rb 6 = bracketR j.hi by
    rw [pb,bracketR,right];rfl) ?_
  have commute (s : State) (a b : Word) :
      (s.put (slot (arg 3)) a).put (slot (arg 2)) b =
      (s.put (slot (arg 2)) b).put (slot (arg 3)) a := by
    simp only [Store.put,Function.update_comm diff]
  rw [commute,again,again,commute,again,again]
  simp +decide [Step.seqList,Step.exec,u,Store.put,cur,lk,BandJob.load]
  rfl

end Second.Pinned
end DCH.Unified.Merger.TwoPhaseEngine
