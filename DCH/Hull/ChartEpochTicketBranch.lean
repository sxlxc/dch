module

public import DCH.Hull.ChartEpochTicketInsert
public import DCH.Hull.ChartEpochTicketRetrieve
public import DCH.Hull.ChartSlotPublishPrune
import Mathlib.Tactic

/-! The deletion prelude copies the successful search result into the ticket port and uses the same bank as insertion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


namespace Bank
variable (Z : Bank W)

def branch : Routine (9+K) 6 :=
  .seq (port 0) (fetch W).code (RegisterMap.program registeredErase Z.route)

def branchWith (alt : Routine 37 6) : Routine (9+K) 6 :=
  .seq (port 0) (fetch W).code (RegisterMap.program (registeredChoice alt) Z.route)

theorem branchWith_runs (alt : Routine 37 6) {n l : ℕ} (go : (registeredChoice alt).Runs (Z.gather (loaded W t)) full n l) :
    (Z.branchWith alt).Runs t (Z.save t full) (n+2) (max t.size l) := by
  have run := RegisterMap.runs (registeredChoice alt) Z.route (loaded W t).reg go
  unfold gather at run
  rw [RegisterMap.store_gather] at run
  have eq : RegisterMap.store Z.route (loaded W t).reg full=Z.save t full := by
    unfold save RegisterMap.store
    congr 1
    funext i
    by_cases mem : ∃j,Z.route j=i
    · obtain ⟨j,rfl⟩ := mem
      rw [RegisterMap.inside,RegisterMap.inside]
    · have outside : ∀j,Z.route j≠i := fun j h => mem ⟨j,h⟩
      rw [RegisterMap.outside _ _ _ outside,RegisterMap.outside _ _ _ outside]
      exact Function.update_of_ne (outside 38).symm _ _
  rw [eq] at run
  exact (Routine.seq_runs (port 0) (fetch_runs W t) run).mono (by omega) le_rfl

theorem branch_runs {n l : ℕ} (go : registeredErase.Runs (Z.gather (loaded W t)) full n l) :
    Z.branch.Runs t (Z.save t full) (n+2) (max t.size l) :=
  Z.branchWith_runs (Owner.openOccurrence.code 0) go

def Higher (a : State hs hp j) (p : Point) (big : 256≤j) (live : p∈a.data.live)
    (t : Memory K 6) (h : Rows 6) (scope : Option (Finset ℕ) := none) : Prop :=
  let b := (a.erase p big live).ret
  ∃v addr td c dir table ids x w H mate r book g,
    W.Entry b v addr td b.book ⟨t.extra,h⟩ scope ∧
    Holds c a dir table ids (Z.gather t) x w H mate r book g td v.live ∧
    Outside c h w book td v.live ∧
    Owner.Positive a p big live table x H dir (desk (Z.gather t)) ∧
    (Z.gather t).reg 33=incidence c p

end Bank

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
