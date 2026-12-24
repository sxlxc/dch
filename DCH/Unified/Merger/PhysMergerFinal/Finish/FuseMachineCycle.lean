module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineDispatch
import Mathlib.Tactic

/-! A full iteration advances by exactly one ordinary cell. -/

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

theorem extend_actions {m n : ℕ} {rows : List Job} {mid : Data}
    (one : Actions I root rows x h mid g m)
    (more : Actions I root js mid g dst k n) :
    Actions I root (rows++js) x h dst k (m+n) := by
  induction one with
  | nil => simpa using more
  | cons step act ih =>
    rw [List.cons_append,Nat.add_assoc]
    exact .cons step (ih more)

def cycle : Prog := chain (beginRow.toRoutine (low 8)) (chain bySide (chain finishCell advance))

theorem cycle_runs (a : Access I root P src)
    (ready : Executing I P old src x h (jobs (z::zs))) (mask : Compressed x h s0.heap)
    (seq : spine src = pre_ ++ (z::zs) ++ post_)
    (out : ∀ q ∈ zs, .ptr q.addr ≠ sentinel post_)
    (cur : Queued root (sentinel post_) (z::zs) s0) :
    ∃ s1 dst g ticks, cycle.Runs s0 s1 (rate * ticks+45) (s0.size+6) ∧
      Actions I root (Fuse.inside z::extra z zs) x h dst g ticks ∧ Compressed dst g s1.heap ∧
      Queued root (sentinel post_) zs s1 := by
  obtain ⟨u,read,hp,hdr,args⟩ := beginRow_runs cur (rowOf a ready mask seq)
  rw [jobs] at ready
  obtain ⟨v,mid,g,n,go,p,pack,state,key⟩ := invoke a ready
    (show Compressed x h u.heap by rw [hp]; exact mask) args hdr rfl
  obtain ⟨r,dst,k,m,last,q,rep,stored,stop⟩ :=
    finishCell_runs a (ready.tick a.preserved p) pack seq out state key
  obtain ⟨w,done,heap,valid⟩ := advance_runs stored stop

  have cost := Routine.seq_runs (low 8) read
    (Routine.seq_runs (low 8) go (Routine.seq_runs (low 8) last done))
  have h1 := read.output_size
  have h2 := go.output_size
  have h3 := last.output_size
  exact ⟨w,dst,k,n+m,cost.mono (by rw [Nat.mul_add];omega) (by omega),
    .cons p q,by rw [heap]; exact rep,valid⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
