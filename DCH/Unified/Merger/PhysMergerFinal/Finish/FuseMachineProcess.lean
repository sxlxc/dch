module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachinePin
import Mathlib.Tactic

/-! Replace and repin a single interval between physically located markers. -/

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
open MergerInit.Machine (lift bank)
variable {s0 s1 : Board} {job : Job}

structure Addressed (job : Job) (root : ℕ) (s : Board) : Prop extends Saved job s where
  east : s.reg (low 0) = .ptr job.east.addr
  west : s.reg (low 1) = .ptr job.west.addr
  tag : s.reg (low 2) = .ptr root

def process (d : Bool) : Prog := chain (stage (lift (washProgram d))) reinstate

theorem process_runs (a : State x root h)
    (links : ∀ b, Links h root b (x.cuts b)) (mask : Compressed x h s0.heap) (ok : Allowed x h)
    (lane : x.lane job.lane = pre ++ vs ++ tail)
    (west : Separate vs pre) (east : Separate vs tail)
    (lo : s0.reg (low 0) = front (vs.map Loc.addr))
    (hi : s0.reg (low 1) = optPtr (vs.map Loc.addr).getLast?)
    (tag : s0.reg (low 2) = .ptr root)
    (args : Saved job s0) (org : HasOrigin x job) :
    ∃ s1 dst g t gone,
      (process job.lane).Runs s0 s1 (washCharge vs gone + 3*predClock polyCmpX + 122) (s0.size+3) ∧
      Processed x (rinse h vs) root job.lane vs dst g t gone ∧
      Compressed dst (repinned job vs g) s1.heap ∧ persist s1 = persist s0 ∧
      s1.reg (low 2) = .ptr root := by
  obtain ⟨t,dst,g,gone,go,p,l,r,k⟩ := washProgram_runs (s:=core s0)
    a links mask ok lane west east lo hi tag
  obtain ⟨u,run,eq,keep⟩ := stage_runs (s0:=s0) (bank go)
  have hp : u.heap = t.heap := congrArg Store.heap eq
  have anc : Anchored u.heap job vs := by rw [hp]; exact p.anchored lane org

  have reg (i) : u.reg (low i) = t.reg i := congrArg (fun z => z.reg i) eq
  obtain ⟨w,post,heap,cold,key⟩ := reinstate_runs anc (args.pass keep)
    ((reg 0).trans (l.trans lo)) ((reg 1).trans (r.trans hi))
  have size : (core s0).size = s0.size := rfl
  have used := run.output_size
  refine ⟨w,dst,g,t,gone,(Routine.seq_runs (low 8) run post).mono (by omega) (by omega),p,?_,
    cold.trans keep,key.trans ((reg 2).trans (k.trans tag))⟩
  rw [heap,hp]
  exact putPins_mask p.compressed

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
