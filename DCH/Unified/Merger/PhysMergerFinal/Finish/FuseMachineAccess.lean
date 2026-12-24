module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineAcross
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseExecute
import Mathlib.Tactic

/-! The invariant needed by the physical marker sweep. -/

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

structure Access (I : Params → Inputs) (root : ℕ) (P : Data → Heap → Prop) (src : Data) : Prop where
  preserved : Preserved I root P
  state : ∀ {x h}, P x h → Chord.State x root h ∧ (∀ b, Links h root b (x.cuts b)) ∧ Allowed x h
  header : ∀ {x h g pre z post}, P x h → Relabeled src x → Compressed x h g →
    spine src = pre ++ z::post → Header g z (optPtr (post.head?.map SiteData.addr))
  probe : ∀ {old x h g job js}, Executing I P old src x h (job::js) → Compressed x h g →
    ∃ ll rr, Probed x I job g ll rr

theorem invoke (a : Access I root P src)
    (ready : Executing I P old src x h (job::js)) (mask : Compressed x h s0.heap)
    (args : Addressed job root s0) (hdr : RowState z stop next s0)
    (lane : job.lane = !z.polarity) :
    ∃ s1 dst g ticks,
      bySide.Runs s0 s1 (rate * ticks+1) (s0.size+3) ∧
      Action I root job x h dst g ticks ∧ Compressed dst g s1.heap ∧
      RowState z stop next s1 ∧ s1.reg (low 2) = .ptr root := by

  obtain ⟨st,ln,ok⟩ := a.state ready.represented
  obtain ⟨ll,rr,probe⟩ := a.probe ready mask
  obtain ⟨s1,dst,g,ticks,run,one,packed,keep,tag⟩ :=
    step_runs st ln mask ok args probe (ready.running.mono fun _ t => ⟨t.1,t.2.1 _⟩)
  rw [lane] at run
  exact ⟨s1,dst,g,ticks,(bySide_runs hdr run).mono le_rfl (by omega),one,packed,hdr.pass keep,tag⟩

def sentinel (post : List SiteData) : Word := optPtr (post.head?.map SiteData.addr)

theorem rowOf (a : Access I root P src) (ready : Executing I P old src x h js)
    (mask : Compressed x h g) (eq : spine src = pre_ ++ (z::zs) ++ post_) :
    Header g z (cursor (sentinel post_) zs) := by
  obtain ⟨lab⟩ := ready.label
  have field := a.header ready.represented lab mask
    (show spine src = pre_ ++ z::(zs++post_) from by simp [eq])
  cases zs <;> exact field

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
