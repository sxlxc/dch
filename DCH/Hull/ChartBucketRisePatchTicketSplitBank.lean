module

public import DCH.Hull.ChartBucketRisePatchTicketSplitStep
public import DCH.Hull.ChartBucketRisePatchTicketShallow
import Mathlib.Tactic

/-! Reserve once for the first root split. An endpoint that overflows a flat store creates exactly one event of height one, and subsequent fitting keys cannot regenerate this reserve. -/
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


variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
open Perturb Filter
open Buckets.Seek.Up.Flat.Rise.Adapter.Probe (accepts)
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open Buckets.Seek.Up.Flat.Rise.Adapter.Probe (CanInsert CanPass Base)
open Buckets.Seek.Up.Flat.Rise (interim past track values stageOf)
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Fits)
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort (fit_events)
open Buckets.Seek (order)
open Sentinels.Symbolic (Leaf)
open IntervalTree.BTree Maintenance
variable {x : Leaf} {xs ys : List Leaf} {r₀ : Rise.Adapter.Probe.Base}

def splitPrice₁ (M j : ℕ) :=
  (65536*splitPrice (degree j) (chunkSize j) 1+1+blockCap j*(2*(2*chunkSize j)))*
    (Buckets.Split.unit M+148+2*BucketMemory.Native.charge (j^4))

def reserveSplit (M j : ℕ) (idx : Buckets.Epoch) :=
  if Shallow idx then splitPrice₁ M j else 0

theorem split_event (root : idx.tree.root=.live 1 z)
    (miss : ¬Fits c idx x) :
    ∃ev,(Buckets.Split.changed c idx x).events=[ev] ∧ ev.height=1 := by
  have different : order c x 1 z≠.eq := by
    intro hit
    apply miss
    intro k v ptr
    have eq := ptr.symm.trans root
    obtain rfl := Nat.succ.inj (Sentinels.Symbolic.Root.live.inj eq).1
    obtain rfl := eq_of_heq (Sentinels.Symbolic.Root.live.inj eq).2
    exact .inl hit
  have full : 2*degree c.exponent≤z.2.arity := by
    by_contra! less
    apply miss
    intro k v ptr
    have eq := ptr.symm.trans root
    obtain rfl := Nat.succ.inj (Sentinels.Symbolic.Root.live.inj eq).1
    obtain rfl := eq_of_heq (Sentinels.Symbolic.Root.live.inj eq).2
    exact .inr less
  obtain ⟨l,r,split_⟩ := Buckets.Seek.Up.pair idx x (order c x 1 z) full
  have one := Buckets.Seek.Up.local_batch (epoch:=idx) idx.tree.fresh rfl different
  rw [split_] at one
  simp only [Buckets.Split.changed,Sentinels.Symbolic.put,root,one,Sentinels.Symbolic.attach]
  exact ⟨_,rfl,rfl⟩

theorem event_charge (M : ℕ) (ready : CanInsert c idx x) (η : ℝ) (anchor : Option ℕ) :
    let es := Buckets.Split.realEvents c η (Buckets.Split.changed c idx x).events
    let units := es.map (splitUnits (degree c.exponent) (chunkSize c.exponent) (blockCap c.exponent) anchor)
    units.sum*Buckets.Split.rate M c+reserveSplit M c.exponent (Buckets.Split.inserted c idx x)≤
      reserveSplit M c.exponent idx := by
  dsimp only
  by_cases fits : Fits c idx x
  · simp only [(fit_events ..).mp fits,Buckets.Split.realEvents,List.map_nil,List.sum_nil,
      Nat.zero_mul,Nat.zero_add,reserveSplit]
    split
    · rename_i shallow
      rw [ite_eq_left shallow.before_key]
    · exact Nat.zero_le _
  obtain ⟨z,root⟩ := ready.resolve_left fits
  have old : Shallow idx := by
    intro n t ptr
    exact (Sentinels.Symbolic.Root.live.inj (ptr.symm.trans root)).1.le
  have after_ : ¬Shallow (Buckets.Split.inserted c idx x) := fun shallow => fits shallow.fits
  obtain ⟨ev,event,height⟩ := split_event root fits
  simp only [event,Buckets.Split.realEvents,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,reserveSplit,ite_eq_right after_,ite_eq_left old]
  apply Nat.mul_le_mul_right
  unfold splitUnits
  rw [show (ev.real c.tag η).height=1 from height]
  split <;> omega

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
