module

public import DCH.Hull.ChartEpochTicketFirstAdd
import Mathlib.Tactic

/-! Connect consecutive public calls and derive deletion's rank test directly from the first insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock


/-- At a public call boundary only the public argument ports are supplied
anew. All private registers and the heap are inherited from the caller. -/
def nextRequest (t : Work 105) (p : Point) : Work 105 :=
  ((t.put (port 1) (.scalar p.1)).put (port 2) (.scalar p.2))

theorem next_argument (t : Work 105) (p : Point) : Argument (nextRequest t p) p := by
  change (nextRequest t p).reg (port 1)=_ ∧ (nextRequest t p).reg (port 2)=_
  simp [nextRequest,Store.put,show port (K:=width+105) 1 ≠ port 2 by decide]

theorem next_private (t : Work 105) (p : Point) : (nextRequest t p).extra=t.extra := by
  funext i
  change (nextRequest t p).reg (Epoch.slot i)=_
  simp only [nextRequest,Store.put,Function.update_of_ne (Epoch.slot_ne _ _)]
  rfl

theorem Serving.nextRequest (old : Serving a t h c f A) (p : Point) :
    Serving a (Terminal.nextRequest t p) h c f A := by
  refine ⟨?_,?_,?_⟩ <;> rw [next_private]
  · exact old.active
  · exact old.root
  · exact old.index

set_option maxRecDepth 4096 in
theorem first_rank (hs : Merger.Spec ops rep φ C) (p : Point) (big : 256≤j) (room fresh) :
    let a := startState hs j
    let b := (a.add p big room fresh).ret
    ∃live,Owner.rankZero b p live ∧ b.data.live={p} := by
  let a := startState hs j
  let b := (a.add p big room fresh).ret
  have only : b.data.live={p} := (a.add_ok p big room fresh base_mono).2.1
  have live : p∈b.data.live := by rw [only];simp
  obtain ⟨r,_,_,ranks,_⟩ := Slot.tagged_choice a p big room fresh
  have eq : b.data.frame.epoch.head.ranks=[[r]] := ranks
  have at_ := Slot.target_active b p live
  refine ⟨live,?_,only⟩
  change Slot.target b p live∈b.data.frame.epoch.head.ranks.headD []
  rw [eq] at at_ ⊢
  simpa using at_

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
