module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineCycle
import Mathlib.Tactic

/-! Traverse all renewed ordinary cells, in spine order, with at most two jobs per cell. -/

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



open SpineCore (spine)
variable {s0 s1 : Board} {job : Job} {z y : SiteData} {stop next : Word}
  {pre_ post_ zs : List SiteData} {old src dst : Data} {P : Data → Heap → Prop}
  {js : List Job} {ticks : ℕ}

def program : Prog := repeatWhileNeq (high 0) (high 1) (low 8) cycle

theorem program_runs (a : Access I root P src)
    (ready : Executing I P old src x h (jobs zs)) (mask : Compressed x h s0.heap)
    (seq : spine src = pre_ ++ zs ++ post_)
    (out : ∀ q ∈ zs, .ptr q.addr ≠ sentinel post_)
    (cur : Queued root (sentinel post_) zs s0) :
    ∃ s1 dst g ticks,
      program.Runs s0 s1 (rate * ticks + 47*zs.length + 1) (s0.size+6*zs.length) ∧
      Actions I root (jobs zs) x h dst g ticks ∧ Compressed dst g s1.heap ∧
      Queued root (sentinel post_) [] s1 := by
  induction zs generalizing pre_ x h s0 with
  | nil =>
    have yes : s0.reg (high 0) = s0.reg (high 1) := cur.first.trans cur.until_.symm
    have base : program.Runs s0 s0 1 s0.size := whileNeq_done yes
    exact ⟨s0,x,h,0,by simpa using base,.nil,mask,cur⟩
  | cons z zs ih =>
    have ne : s0.reg (high 0) ≠ s0.reg (high 1) := by
      rw [cur.first,cur.until_];exact out _ List.mem_cons_self
    obtain ⟨u,mid,g,n,run,steps,pack,key⟩ :=
      cycle_runs a ready mask seq (fun q m => out q (List.mem_cons_of_mem _ m)) cur

    have orig : Executing I P old src x h ((Fuse.inside z::extra z zs) ++ jobs zs) := ready
    obtain ⟨t,dst,k,m,rest,acted,kept,done⟩ :=
      ih (pre_:=pre_++[z]) (orig.run a.preserved steps) pack (by simp [seq])
        (fun q mq => out _ (List.mem_cons_of_mem _ mq)) key
    have sz := run.output_size
    refine ⟨t,dst,k,n+m,(whileNeq_step ne run rest).mono ?_ ?_,extend_actions steps acted,kept,done⟩
    · rw [Nat.mul_add,List.length_cons];omega
    rw [List.length_cons];omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
