module

public import DCH.Hull.ChartEpochTicketTests
import Mathlib.Tactic

/-! The total number of forced moves on a journal equals the failure count of its real execution. Projecting a pair of heaps preserves this count. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Buckets (Config)
open Buckets.Stream (inserted schedule removed)
open Maintenance Perturb Filter
open Sentinels.Symbolic (Report editReal retired powers)
namespace Terminal

variable {c : Config} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}
  {v : ℝ → Point → Point} {getId : ℝ → Point → ℕ}

local notation "base" => baseHeap.toVerticalHeap

def forcedCount (c : Config) (idx : Buckets.Epoch) : SCall → ℕ
  | .publish ids rs => (trials c idx ids rs).length
  | .erase _ => 0

def advance (c : Config) (idx : Buckets.Epoch) (cmd : SCall) :=
  (cmd.exec base c.point (powers c.tag) c.tag c.exponent idx).ret.data

def transfers (c : Config) : Buckets.Epoch → List SCall → ℕ
  | _,[] => 0
  | idx,cmd::cs => forcedCount c idx cmd+transfers c (advance c idx cmd) cs

theorem transfers_real (c : Config) (idx : Buckets.Epoch)
    (agree : ∀ cmd∈cs, Agrees c.tag v getId cmd.reports) :
    ∀ᶠ η in PositiveLimit,transfers c idx cs=SecondaryCall.sumFails base c.point (getId η)
      c.exponent (idx.real c.tag η) (cs.map (Sentinels.Symbolic.Call.real (v η) c.tag η)) := by
  induction cs generalizing idx with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons cmd cs ih =>
    have first : ∀ᶠ η in PositiveLimit,forcedCount c idx cmd=
        (cmd.real (v η) c.tag η).fails base c.point (getId η) c.exponent (idx.real c.tag η) := by
      cases cmd with
      | erase => exact Eventually.of_forall fun _ => rfl
      | publish ids rs =>
        filter_upwards [trials_real c idx ids (rs:=rs) (agree (.publish ids rs) List.mem_cons_self)]
          with η tested
        exact congrArg List.length tested
    filter_upwards [first,(cmd.exec_real base c.point c.tag c.tag v getId c.exponent idx
      (agree cmd List.mem_cons_self)).2, ih (advance c idx cmd) (fun x hx => agree x (.tail _ hx))]
      with η n step tail
    rw [transfers,List.map_cons,SecondaryCall.sumFails,n,step]
    exact congrArg (_+·) tail

theorem transfers_project {H : Type} {D : ℕ→ℕ} (hp : VerticalHeap H D)
    (e : Columns.Dictionary.Key ↪o Columns.Dictionary.Key) (d : ℕ→Point) (tag : Point→ℕ)
    (j : ℕ) (s : Maintenance.Mutable (H×H)) (cs : List SecondaryCall) :
    SecondaryCall.sumFails hp (Relabel.point e ∘ d) tag j (Relabel.mutable e s) cs=
      SecondaryCall.sumFails (Relabel.both hp e) d tag j s cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons cmd cs ih =>
    rw [SecondaryCall.sumFails,SecondaryCall.sumFails,(Relabel.exec_projects hp e d tag j s cmd).1,ih]
    apply congrArg (·+_)
    cases cmd with
    | erase => rfl
    | publish ids rs =>
      simp only [SecondaryCall.fails,tested,(Relabel.keys_projects hp e d _ s _).1,
        (Relabel.writes_projects hp e d _ _).1,Buckets.Batch.failures_project]
      rfl

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
