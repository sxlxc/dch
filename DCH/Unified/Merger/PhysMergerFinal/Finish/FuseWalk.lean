module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseHop
import Mathlib.Tactic

/-! A walk on the compressed lane. The loop sees one raw edge or one
entire cut per iteration, regardless of the length of a retired span. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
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

def color : Micro := .ifEq 0 1 .skip (.write 0 7 4)
def turn (d : Bool) : Micro := .seq (hop d) color
def sweep (d : Bool) : Code := repeatWhileNeq 0 1 8 ((turn d).toRoutine 8)

def tint (h : Heap) (a r : Loc) := if a.addr = r.addr then h else deep h a

inductive Walk (root : ℕ) (d : Bool) (r : Loc) :
    Heap → Loc → Heap → ℕ → List Cut → Prop
  | done (h : Heap) : Walk root d r h r h 0 []
  | pass {h f g : Heap} {v a : Loc} {n} {gone : List Cut} {removed : Option Cut}
      (more : v.addr ≠ r.addr) (one : Hop h root d v a f removed) (live : a.addr ∈ f)
      (tail : Walk root d r (tint f a r) a g n gone) :
      Walk root d r h v g (n+1) (removed.toList ++ gone)

theorem turn_runs (step : Hop s.heap root d v a g removed)
    (pos : s.reg 0 = .ptr v.addr) (safe : Safe root r s) (live : a.addr ∈ g) :
    ∃ t, ((turn d).toRoutine 8).Runs s t 37 s.size ∧ Safe root r t ∧ t.reg 3 = s.reg 3 ∧
      t.reg 0 = .ptr a.addr ∧ t.heap = tint g a r := by
  obtain ⟨u,go,ok,left,right,hp⟩ := hop_exec step pos safe
  let t : Mem := ⟨u.reg,tint g a r⟩
  have body : (turn d).exec s = some t := by
    rw [turn,Step.exec,go,Option.bind_some]
    by_cases eq : a.addr = r.addr
    · rw [color,Step.exec,ite_eq_left (right.trans ((congrArg Word.ptr eq).trans ok.1.symm)),
        Step.exec]
      simp [t,tint,eq,←hp]
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp live
    simp [t,color,tint,eq,right,ok.1,ok.2.2.1,Step.exec,hp,deep,updField,rd]
  exact ⟨t,(Step.sound _ _ body).1,ok,left,right,rfl⟩

theorem sweep_runs (path : Walk root d r s.heap v g n gone)
    (pos : s.reg 0 = .ptr v.addr) (safe : Safe root r s) :
    ∃ t, (sweep d).Runs s t (39*n+1) s.size ∧ Safe root r t ∧ t.reg 3 = s.reg 3 ∧
      t.reg 0 = .ptr r.addr ∧ t.heap = g := by
  generalize eq : s.heap = h at path
  induction path generalizing s with
  | done =>
    exact ⟨s,whileNeq_done (pos.trans safe.1.symm),safe,rfl,pos,eq⟩
  | pass more one live _ ih =>
    rw [←eq] at one
    obtain ⟨u,go,ok,left,next_,hp⟩ := turn_runs one pos safe live
    obtain ⟨t,run,valid,old,done,out⟩ := ih next_ ok hp
    have ne : s.reg 0 ≠ s.reg 1 := by simp [pos,safe.1,more]
    exact ⟨t,(whileNeq_step ne go run).mono (by omega) (by simpa using go.output_size),
      valid,old.trans left,done,out⟩

def start : Micro := .seqList [.copy 0 3,.const 1 4,.clear 8]
def rewind : Micro := .copy 3 0
def cross (d : Bool) : Code := .seq 8 (start.toRoutine 8) (.seq 8 (sweep d) (rewind.toRoutine 8))

theorem cross_runs (path : Walk root d r s.heap l g n gone)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t, (cross d).Runs s t (39*n+9) s.size ∧ t.heap = g ∧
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

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
