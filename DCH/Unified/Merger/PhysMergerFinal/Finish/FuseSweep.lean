module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseContact
import Mathlib.Tactic

/-! Loop through one representative per covered run. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

variable {n : ℕ} {gone : List Cut} {removed : Option Cut}

def sweep (d : Bool) : Code := repeatWhileNeq 0 1 8 ((advance d).toRoutine 8)

inductive Path (root : ℕ) (d : Bool) (r : Loc) : Heap → Loc → Heap → ℕ → Prop
  | done (h : Heap) : Path root d r h r h 0
  | pass {h g f : Heap} {v a : Loc} {n}
      (more : v.addr ≠ r.addr) (one : Motion h root d r v a f) (tail : Path root d r f a g n) :
      Path root d r h v g (n+1)

theorem sweep_runs (path : Path root d r s.heap v g n)
    (pos : s.reg 0 = .ptr v.addr) (safe : Safe root r s) :
    ∃ t, (sweep d).Runs s t (43*n+1) s.size ∧ Safe root r t ∧ t.reg 3 = s.reg 3 ∧
      t.reg 0 = .ptr r.addr ∧ t.heap = g := by
  generalize eq : s.heap = h at path
  induction path generalizing s with
  | done =>
    exact ⟨s,whileNeq_done (pos.trans safe.1.symm),safe,rfl,pos,eq⟩
  | pass more one _ ih =>
    rw [←eq] at one
    obtain ⟨u,go,ok,left,next_,hp⟩ := advance_runs one pos safe
    obtain ⟨t,run,valid,old,done,out⟩ := ih next_ ok hp
    have ne : s.reg 0 ≠ s.reg 1 := by simp [pos,safe.1,more]
    exact ⟨t,(whileNeq_step ne go run).mono (by omega) (by simpa using go.output_size),
      valid,old.trans left,done,out⟩

def cross (d : Bool) : Code := .seq 8 (start.toRoutine 8) (.seq 8 (sweep d) (rewind.toRoutine 8))

theorem cross_runs (path : Path root d r s.heap l g n)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t, (cross d).Runs s t (43*n+9) s.size ∧ t.heap = g ∧
      t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root := by
  let u := ((s.put 3 (.ptr l.addr)).put 4 (.scalar 1)).put 8 .nil
  have setup : start.exec s = some u := by simp [start,Step.seqList,Step.exec,u,lo]
  have one : (start.toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ setup).1
  obtain ⟨v,run,ok,left,_,hp⟩ := sweep_runs (s:=u) path lo ⟨hi,tag,rfl,rfl⟩
  have reg : v.reg 3 = .ptr l.addr := left
  have back : (rewind.toRoutine 8).Runs v (v.put 0 (.ptr l.addr)) 1 v.size :=
    (Step.sound _ _ (by rw [rewind,Step.exec,reg])).1
  have size : u.size = s.size := rfl
  have pk := run.output_size
  exact ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 run back)).mono (by omega) (by omega),
    hp,rfl,ok.1,ok.2.1⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
