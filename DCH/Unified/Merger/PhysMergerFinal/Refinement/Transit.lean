module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Decoded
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

open Mixed.Sweep (resume)
open TieBookWrapper (volume)
abbrev Slots := Whole + Wide
abbrev RunMem := Store Slots 10

def raiseIndex (i : Fin Launch.StageWidth) : Fin Whole :=
  Fin.castAdd Count (Fin.castAdd R_tp i)

def widenSource : Source Launch.StageWidth → Source Whole
  | .clear => .clear
  | .copy i => .copy (raiseIndex i)
  | .read i j => .read (raiseIndex i) j

def transit (b : Bool) : Routine Slots 10 :=
  .seq (Fin.castAdd Wide stop) (FrontWire.fill (fun i => widenSource (ports i)))
    (RegisterMap.program (Forward.resume b) (Banks.right Whole Wide))

theorem fullLoad (a : Enclosed w t) (snap : Snapshot w t r)
    (head : regs (high 16) = front (rows.map SiteData.addr)) (v : State) :
    Load (finish r regs v (roles b w.sites)) (fun i => widenSource (ports i)) (start w v.heap rows).reg := by
  let d : Board := {(r.extend regs) with heap := v.heap}
  have empty (n) : Load d (blank n) (fun _ => .nil) := fun _ => rfl
  have ptr : d.reg (helper 16) = _ := (Banks.right_reg ..).trans head
  have q : Load d inputs (queue rows).reg :=
    (empty _).update (port 1) (x:=.copy (helper 16)) ptr.symm
  have tr : Load d patch w.z.reg := fun i => (snap.tree_reg a regs i).symm
  have ok : Load d ports (start w v.heap rows).reg :=
    (((((empty _).pair q v.heap).pair tr v.heap).pair (empty _) v.heap |>.pair
      (empty _) v.heap).pair (empty _) v.heap)
  have eq (j) : (finish r regs v (roles b w.sites)).reg (raiseIndex j) = d.reg j :=
    (Banks.left_reg ..).trans (Banks.left_reg ..)
  intro i
  have src := ok i
  change (widenSource (ports i)).Gives _ _
  cases e : ports i <;> rw [e] at src <;>
    simp only [widenSource,Source.Gives,eq] at src ⊢ <;> exact src

theorem transit_runs (ok : Prepared a r regs v.heap rows n)
    (edit : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) (c : Conditions w)
    (search : Bool → MergerBands.Update.Query)
    (room : v.size + 24*itemRate*(volume I + xs.length) ≤ limit) (scratch : Fin Wide → Word) :
    let y := finish r regs v (roles b w.sites)
    ∃ k, ∃ outcome : WideMem, (transit b).Runs (y.extend scratch)
      (Banks.store y.reg outcome.reg outcome.heap) (2*Wide+1+k) limit ∧
      ∀ᶠ τ in PerturbCmp.levels, Nonempty (Pass a v.heap rows τ outcome k) := by
  intro y
  obtain ⟨k,outcome,go,after_⟩ := ok.common edit legal c search room
  have head := ok.head
  obtain ⟨⟨_,_,res,_⟩⟩ := ok
  have setup := FrontWire.fill_runs (fullLoad a res.book head v) scratch
  have tail := Banks.right_runs (a:=y.reg) go
  exact ⟨k,outcome,(Routine.seq_runs _ setup tail).mono le_rfl
    (max_le (le_trans (Nat.le_add_right ..) room) le_rfl),after_⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
