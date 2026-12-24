module
public import DCH.Unified.Merger.PhysMergerFinal.Interleave.Driver
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Reports
import Mathlib.Tactic

/-! Mixed-sweep accounting for the two postprocessing stages. One record
is read per queued site plus two more for every split decision. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Interleave
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Decode (Signal Tape Stacked Grouped Traced)
open Reverse (Entry Sheet Links)
open Refinement (Arena active Extra Whole Mode Roles Contacts Identified description mode)
open Launch (Report oldInner edited family StageWidth BankSize)
open Refresh (Parcel Packet)
open CertRefine.Seed (Contains)
open Probe (Count pos)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g : Heap} {r : Report} {tags : Roles}
  {d t v : Arena} {s : State} {i : Fin 24} {side : Bool}
  {ds : List Signal} {cs : List (List Signal)} {es ys : List Entry} {en : Entry}
  {k limit n : ℕ}
variable {A B bands : List (Band w τ)} {plans : List (Packet w τ)}
  {W : EdgeWindows (oldInner w τ) (discretize (edited w τ) (family w τ))}
  {rs : List (Refine.Report (oldInner w τ) (edited w τ) (family w τ))}
  {p₀ : Packet w τ}

open GuardWindowBridge Schedule

theorem queue_count {S T : Finset Point} {H : Finset Shortcut} (plans : List (Parcel S T H)) :
    (plans.flatMap Parcel.items).length ≤ plans.length := by
  induction plans with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have count : p.items.length ≤ 1 := by
      cases p with
      | reverse o => cases o <;> simp [Parcel.items]
      | probe => exact le_rfl
    omega

variable {S T : Finset Point} {H : Finset Shortcut} {plans : List (Parcel S T H)}
  {W : EdgeWindows S (discretize T H)}
  {jobs : List (Refine.Job S T H)} {rs : List (Refine.Report S T H)}
  {before fresh : List Event} {ys : List SiteData} {tested picked : ℕ}

theorem tape_bound (short : plans.length ≤ 24)
    (trace : Traced τ W (plans.flatMap Parcel.items) rs ds)
    (res : Refresh.SweepResult τ W jobs before fresh ys tested picked rs) :
    ds.length ≤ 24+2*picked := by
  rw [trace.length,res.decisions]
  exact Nat.add_le_add_right ((queue_count plans).trans short) _

theorem cost_bound (short : plans.length ≤ 24)
    (trace : Traced τ W (plans.flatMap Parcel.items) rs ds)
    (res : Refresh.SweepResult τ W jobs before fresh ys tested picked rs) :
    Decode.reduceCost ds.length + 1 + 220*24 ≤ 6172 + 74*picked := by
  have le := tape_bound short trace res
  unfold Decode.reduceCost Decode.turnCost
  rw [show Decode.turn.cost = 35 by decide]
  omega


end DCH.Unified.Merger.PhysMergerFinal.Start.Interleave
