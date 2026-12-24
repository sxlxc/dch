module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineProcess
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseActions
import Mathlib.Tactic

/-! One physical job, including both marker probes, clearing, renewal and repinning. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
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

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open AdjacentRun Seek

variable {s0 s1 : Board} {job : Job} {ll rr : Option Loc}

def step (d : Bool) : Prog := chain (stage begin_) (process d)
def rate := 4 * predClock polyCmpX + 400

structure Probed (x : Data) (I : Params → Inputs) (job : Job) (h : Heap)
    (ll rr : Option Loc) : Prop where
  left : Found h true job.west.addr (token ll)
  right : Found h false job.east.addr (token rr)
  origin : HasOrigin x job
  answer : ∀ᶠ τ in levels, ∃ m : Opening x I job.lane τ,
    (Details τ job m ∧ m.lo.1 ≤ m.hi.1) ∧
    Seek.Answer true τ ((I τ).side job.lane).toFinset (x.family τ job.lane) m.lo.1 (x.lane job.lane) ll ∧
    Seek.Answer false τ ((I τ).side job.lane).toFinset (x.family τ job.lane) m.hi.1 (x.lane job.lane) rr

theorem step_runs (a : State x root h)
    (links : ∀ b, Links h root b (x.cuts b)) (mask : Compressed x h s0.heap) (ok : Allowed x h)
    (args : Addressed job root s0) (probe : Probed x I job s0.heap ll rr)
    (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ Tracked x (I τ) τ job.lane) :
    ∃ s1 dst g ticks,
      (step job.lane).Runs s0 s1 (rate * ticks) (s0.size+3) ∧
      Action I root job x h dst g ticks ∧ Compressed dst g s1.heap ∧
      persist s1 = persist s0 ∧ s1.reg (low 2) = .ptr root := by

  obtain ⟨t,pre,vs,tail,go,hp,lane,west,east,lo,hi,tag,details⟩ :=
    Seek.locate (s:=core s0) (P:=fun τ m => Details τ job m ∧ m.lo.1 ≤ m.hi.1)
      a mask probe.left probe.right args.east args.west geo probe.answer
  obtain ⟨u,run,eq,keep⟩ := stage_runs (s0:=s0) go
  have fixed : u.heap = s0.heap := (congrArg Store.heap eq).trans hp
  have mask' : Compressed x h u.heap := by rw [fixed]; exact mask
  have reg (i) : u.reg (low i) = t.reg i := congrArg (fun z => z.reg i) eq
  obtain ⟨w,dst,g,m,gone,rest,out,comp,cold,key⟩ := process_runs a links mask' ok
    lane west east ((reg 0).trans lo) ((reg 1).trans hi) ((reg 2).trans (tag.trans args.tag))
    (args.toSaved.pass keep) probe.origin
  have size : (core s0).size = s0.size := rfl
  have size' : u.size = s0.size := by rw [Store.size,fixed];rfl
  refine ⟨w,dst,_,fee vs gone,(Routine.seq_runs (low 8) run rest).mono ?_ (by omega),
    ⟨pre,vs,tail,g,m,gone,lane,?_,out,rfl,rfl⟩,comp,cold.trans keep,key⟩
  · unfold rate fee washCharge
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega
  filter_upwards [details] with τ hit
  obtain ⟨m,⟨det,bound⟩,eq⟩ := hit
  exact ⟨m,det,bound,eq⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
