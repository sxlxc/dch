module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Tickets
public import DCH.Unified.Merger.PhysMergerFinal.Interleave.Driver
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

open Launch (Report Board Snapshot StageWidth Register treeSlot helper Refreshed baseHeap)
open FrontWire (Source Load pair)
open Mixed.Sweep (Wide WideMem mid enter)
open GuardWindowBridge Schedule
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}

variable {r : Report} {regs : Register} {a : Enclosed w t} {prior rows : List SiteData}
  {g : Heap} {k limit : ℕ}

open Launch (seekOnly selectTime regAt tableMem argReg Width StoreAt table)
open Probe (Count pos)
variable {i : Fin 24} {y₀ : StoreAt}

open Launch (Charge Paid refreshRate workspace)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Launch (End oldInner oldOuter edited family firstX lastX Found Holds index)
open Refresh (Origin Flank Ready Former Packet Parcel Task Clear)
open Set
variable {l rightEnd : End w τ} {j : Task w τ}
  {A B : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {X : ℝ}

open DisjointCoreBack
open Decode (Signal Traced Arrangement Retained Grouped)
open Refresh (SweepResult workJobs)
open GuardWindowBridge.Schedule (Event)
variable {outcome : WideMem} {divHeap : Heap} {ds : List Signal}
variable {rs : Results w τ} {pass : Pass a g rows τ outcome k}
  {es : List Reverse.Entry} {board : Fin Whole → Word}
open Interleave (Stored)

def entering (board : Fin Whole → Word) (pass : Pass a g rows τ outcome k) : Arena :=
  Banks.store board pass.result.reg outcome.heap

def decodeAll : Routine (Whole + R_tp) 10 := .seq (Banks.right Whole R_tp (port 27))
  (writeEntry Decode.reduce) Interleave.program

structure Decoded (pass : Pass a g rows τ outcome k) (board : Fin Whole → Word)
    (target : Arena) (rs : Results w τ) (dv : Heap) (es : List Reverse.Entry) : Prop where
  sweep : SweepResult τ (windows w τ) (pass.plans.flatMap Parcel.jobs) []
    pass.events pass.parked pass.tested pass.picked rs
  tickets : Tickets pass dv
  board_eq : target.base.reg = board
  saved_eq : saved (active target) =
    Function.update (saved pass.result) (arg 3) (Reverse.cur es)
  sheet : Reverse.Sheet w.data (!b) (rack w pass.events dv) target.heap es
  fit : List.Forall₂ (Reverse.Fits τ) (Parcel.assemble pass.plans rs).reverse es
  parked : (es.filterMap Reverse.Entry.stationary).Perm pass.parked
  near : Forward.NearBill rs pass.tested pass.picked

theorem Pass.decode (p : Pass a g rows τ outcome k) (book : Snapshot w t r)
    (read : Available a r τ) (stored : Stored (entering board p) r (roles b w.sites)) :
    ∃ t rs, ∃ ds : List Signal, ∃ dv es, decodeAll.Runs (entering board p) t (Decode.reduceCost ds.length+1+220*24)
      (outcome.size+24*8) ∧ Traced τ (windows w τ) (p.plans.flatMap Parcel.items) rs ds ∧
      Decoded p board t rs dv es := by
  obtain ⟨rs,ds,sweep,trace,arr,old,near⟩ := p.history.inspect
  obtain ⟨dv,tk,reg,same⟩ := p.tickets arr.rows
  let seed : State := ⟨p.result.reg,outcome.heap⟩
  have seg := arr.seg.move (h:=seed.heap) same
  rw [show saved (initial w g rows) (arg 3) = .nil from
    (Mixed.Sweep.enter_regs (queue rows) (tree w g)).2.1] at seg
  obtain ⟨v,cs,run,stack,head,bank,group,perm,away,keys⟩ := Decode.reduce_runs
    (s:=seed) trace seg.tape seg.top p.empty seg.distinct
  let d := Banks.store board v.reg v.heap
  have act : active d = v := active_store ..
  have store : Stored d r (roles b w.sites) := stored.move
    (funext fun i => (Banks.left_reg ..).trans (Banks.left_reg ..).symm)
  obtain ⟨region,live⟩ := Reverse.reduced p.aligned p.origins arr old reg same perm away keys
  have nil : saved v (arg 9) = .nil := by
    rw [bank,Function.update_of_ne (by decide : arg 9 ≠ arg 3)];exact p.empty
  obtain ⟨t,es,driver,keep,saved',sheet,fits,parked⟩ := Interleave.program_runs (p.modes book read)
    (p.contacts book read) group store tk.contains region live stack (by rw [act];exact head)
    (by rw [act,bank,Function.update_self]) (by rw [act];exact nil)
  rw [act,bank,Function.update_idem] at saved'
  rw [Parcel.workJobs] at sweep
  have size : d.size ≤ outcome.size := run.output_size
  have perm' := perm.filterMap Signal.parked
  rw [Reverse.keep_parked,arr.parked] at perm'
  exact ⟨t,rs,ds,dv,es,(Routine.seq_runs _ (Banks.right_runs (a:=board) run) driver).mono
    le_rfl (max_le (Nat.le_add_right ..) (Nat.add_le_add_right size _)),trace,
    sweep,tk,keep.trans (funext fun i => Banks.left_reg _ _ _ i),saved',sheet,fits,parked.symm.trans perm',near⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
