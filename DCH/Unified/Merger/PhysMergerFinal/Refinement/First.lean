module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Projection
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

open TieBookWrapper (volume)
variable {dest : RunMem} {cost : ℕ}

structure First (a : Enclosed w t) (target : RunMem) (elapsed : ℕ) (τ : Params) where
  r : Report
  regs : Register
  seed : State
  rows : List SiteData
  n : ℕ
  prepared : Prepared a r regs seed.heap rows n
  k : ℕ
  outcome : WideMem
  pass : Pass a seed.heap rows τ outcome k
  reports : Results w τ
  divHeap : Heap
  entries : List Reverse.Entry
  ordered : Decoded pass (finish r regs seed (roles b w.sites)).reg (arena target)
    reports divHeap entries
  price : elapsed ≤ preparation n xs + 1 + (2*Wide+1+k+1+(6172+74*pass.picked))

def runner (b : Bool) : Routine Slots 10 :=
  .seq (Fin.castAdd Wide stop) ((prepare b).bank Wide)
    (.seq (Fin.castAdd Wide stop) (transit b) (RegisterMap.program decodeAll pick))

theorem run_levels (a : Enclosed w t) (s : RunMem)
    (before : (table s.base.base.base.base).base.base.base = record t w.a.pivot)
    (read : Probe.Reading w (table s.base.base.base.base))
    (edit : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) (c : Conditions w)
    (search : Bool → MergerBands.Update.Query)
    (room : maximum t w + 24*itemRate*(volume I + xs.length) + 24*8 ≤ limit) :
    ∀ᶠ τ in levels, ∃ cost target, (runner b).Runs s target cost limit ∧
      Nonempty (First a target cost τ) := by
  obtain ⟨r,regs,seed,ys,n,go,ok⟩ := prepare_runs a s.base before read
  have prep := (prepare b).bank_runs s.extra go
  rw [Store.extend_base] at prep
  have le : seed.size ≤ maximum t w := go.output_size
  obtain ⟨k,outcome,visit_,common⟩ := transit_runs ok edit legal c search
    (Nat.add_le_add_right le (24*itemRate*(volume I+xs.length))) s.extra
  obtain ⟨prior,v,res,_⟩ := ok.result
  filter_upwards [common,available a res.book] with τ phase seen
  obtain ⟨pass⟩ := phase
  let board := (finish r regs seed (roles b w.sites)).reg
  let input := Banks.store board outcome.reg outcome.heap
  obtain ⟨target,rs,ds,dv,es,run,trace,done⟩ :=
    pass.decode res.book seen (stored_board seed regs r pass)
  have eq : arena input = entering board pass := pass.arena _
  have tail := RegisterMap.runs decodeAll pick input.reg run
  rw [←eq,arena,RegisterMap.store_gather] at tail
  have both := Routine.seq_runs (Fin.castAdd Wide stop) prep
    (Routine.seq_runs (Fin.castAdd Wide stop) visit_ tail)
  have cap : outcome.size ≤ maximum t w + 24*itemRate*(volume I+xs.length) := visit_.output_size
  have cap' : maximum t w ≤ limit := by omega
  have charge := Interleave.cost_bound (pass.modes res.book seen).1 trace done.sweep
  refine ⟨_,_,both.mono le_rfl (max_le cap' (max_le (by omega)
    ((Nat.add_le_add_right cap _).trans room))),⟨r,regs,seed,ys,n,ok,k,outcome,pass,
    rs,dv,es,?_,Nat.add_le_add_left (Nat.add_le_add_left charge _) _⟩⟩
  rw [arena,RegisterMap.gather_store]
  exact done

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
