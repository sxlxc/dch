module
public import DCH.Unified.Merger.DisjointCore.LaneAlloc
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

namespace InitLane
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Mem Micro Code Split bit)
open FingerTree24Mut (Step)
open PerturbCmp
open CertRefine.PerturbBridge (guardPt wrap)
variable {d : Directory} {b : Bool} {a f h : Heap} {vs : List Loc} {s : Mem}

def loadPoint : Micro := .seqList [.read 0 0 4,.read 4 0 5,.read 4 1 6,.read 0 1 0]
def loadGuard : Micro := .seqList [.clear 4,.const 0 5,.const 0 6]
def guard (b : Bool) (l : Tie.Layer) (e : Bool) : Code :=
  .seq 8 (loadGuard.toRoutine 8) (push b (.boundary ⟨l,e⟩))

def scan (b : Bool) : Code := repeatWhileNeq 0 8 8
  (.seq 8 (loadPoint.toRoutine 8) (push b (if b then .right else .left)))

theorem guard_runs (l : Tie.Layer) (e : Bool) (init : State d b f vs s) :
    ∃ t v, (guard b l e).Runs s t 44 (s.size+2) ∧ State d b f (v::vs) t ∧
      v.point = guardPt l e ∧ Same s t := by
  let u := ((s.put 4 .nil).put 5 (.scalar 0)).put 6 (.scalar 0)
  have go : (loadGuard.toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ rfl).1
  have st : State d b f vs u := ⟨init.rows,by simpa +decide [u,Store.put] using init.top,
    by simpa +decide [u,Store.put] using init.start,by simpa +decide [u,Store.put] using init.zero⟩
  obtain ⟨t,v,run,done_,eq,same⟩ := push_runs (z:=guardPt l e) st rfl rfl rfl
  exact ⟨_,_,(Routine.seq_runs 8 go run).mono le_rfl (max_le (by omega) le_rfl),
    done_,eq,Same.trans (by simp +decide [Same,u,Store.put]) same⟩

theorem scan_runs {ps : List Point} {ids : List ℕ} {S : Finset Point}
    (init : State d b f vs s) (dir : DirStored10 d f S)
    (inside : ∀ p ∈ ps, p ∈ S) (pkt : Packet10 d f (s.reg 0) ps ids) :
    ∃ t ws, (scan b).Runs s t (48*ps.length+1) (s.size+2*ps.length) ∧
      State d b f ws t ∧ ws.reverse.map Loc.point =
        vs.reverse.map Loc.point ++ ps.map (real ∅ b) ∧ t.reg 1 = s.reg 1 := by
  induction ps generalizing s vs ids with
  | nil =>
    cases ids with
    | nil =>
      have eq : s.reg 0 = .nil := pkt
      exact ⟨s,vs,whileNeq_done (eq.trans init.zero.symm),init,by simp,rfl⟩
    | cons => contradiction
  | cons p ps ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨cur,r,rd,base,tail⟩ := pkt
      obtain ⟨row,lk,x,y⟩ := dir.1 p (inside p List.mem_cons_self)
      obtain ⟨a,part,_⟩ := init.rows
      have read {i r} (l : f.lookup i = some r) : s.heap.lookup i = some r := by
        rw [part.eq];exact rightRead part.sep l
      let z := (((s.put 4 (.ptr (d.base p))).put 5 (.scalar p.1)).put 6 (.scalar p.2)).put 0 (r 1)
      have ev : loadPoint.exec s = some z := by
        simp +decide [loadPoint,Step.seqList,Step.exec,z,Store.put,cur,read rd,base,read lk,x,y]
      have go : (loadPoint.toRoutine 8).Runs s z 7 s.size := (Step.sound _ _ ev).1
      have st : State d b f vs z := ⟨init.rows,by simpa +decide [z,Store.put] using init.top,
        by simpa +decide [z,Store.put] using init.start,by simpa +decide [z,Store.put] using init.zero⟩
      obtain ⟨u,v,one,us,pt,same⟩ := push_runs (z:=real ∅ b p) st
        (by cases b <;> simp +decide [z,Store.put,real,baseOf,optPtr]) rfl rfl
      have tag : (real ∅ b p).tag = if b then .right else .left := by simp [real]
      rw [tag] at one
      have body := Routine.seq_runs 8 go one
      have rest : Packet10 d f (u.reg 0) ps ids := by rw [same.1];exact tail
      obtain ⟨t,ws,run,done_,eq,save⟩ := ih us (fun q m => inside q (.tail _ m)) rest
      have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,init.zero]
      have size := one.output_size
      have sz : z.size = s.size := rfl
      refine ⟨_,_,(whileNeq_step ne body run).mono ?_ ?_,done_,?_,save.trans (same.2.trans ?_)⟩
      · rw [List.length_cons];omega
      · rw [List.length_cons];omega
      · simp [eq,pt]
      simp +decide [z,Store.put]

end InitLane

end DCH.Unified.Merger.DisjointCore
