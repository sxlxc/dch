module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverComponent
import Mathlib.Tactic

/-! Reserve a host row while applying an edit on the combined mutable state. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical
open Buckets (Config Fleet)
open Buckets.Renew.JournalAdapter (Work)
open Slot.Primary.Grove (Archived original)
open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
local notation "slots_" => Buckets.Renew.JournalAdapter.InPlace.Expanded.W 105
variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j N M n fee : ℕ}
  {a b : State hs baseHeap j} {past : Archived rep j} {R T : Finset Point}
  {frame : Rows 6} {big : 256≤j} {p : Point} {del : Bool}
set_option maxRecDepth 6000
open Buckets.Renew (width)
local notation "narrow" => Buckets.Renew.JournalAdapter.InPlace.Expanded.project
namespace Recover
variable {u v z : Machine} {S : Finset Point} {count : ℕ}

namespace Framed
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

structure Mounted (foreign : Finset ℕ) (x : Tracked.Memory8) (past : Archived rep j)
    (a : State hs baseHeap j) (fee : ℕ) (R : Finset Point) (n : ℕ) : Prop where
  closed : Sealed foreign x
  ready : Component foreign (logical x) past a fee R n

theorem Mounted.begin_ (old : Mounted foreign x past a fee R n) :
    Component (Insert.insert (Reserve.high x.heap) foreign) (entryState x) past a fee R n := by
  refine old.ready.transfer (held_of_reg rfl) (Reserve.entry_guard old.closed).live ?_
  intro i off r rd
  have mem : i∈x.heap.keys := by
    simpa only [logical,Arena.project_keys] using
      (show i∈(logical x).heap.keys from Finmap.mem_of_lookup_eq_some rd)
  have ne : i≠Reserve.high x.heap := fun e => Reserve.missing le_rfl (e ▸ mem)
  exact ⟨(Finmap.lookup_insert_of_ne _ ne).trans rd,by simpa [off] using ne⟩

theorem reserved {P : Code} {time peak : ℕ} (old : Sealed foreign x)
    (go : P.Runs (entryState x) u time peak) (out : Component foreign u past a fee R n) :
    ∃t,(Reserve.call P).Runs x t (38*time+9) (x.size+1+time) ∧
      Mounted foreign t past a fee R n := by
  obtain ⟨t,b,run,view⟩ := Reserve.call_runs P (Reserve.entry_guard old)
    (Finset.mem_insert_self ..) go
  have local_ := old.runs (Reserve.growing_call P) run
  refine ⟨t,run,local_,out.transfer (held_of_reg (funext view.ports)) ?_ ?_⟩
  · simpa only [logical,Arena.project_keys] using local_.valid
  intro i miss r read
  obtain ⟨v,hit,fields⟩ := view.shape.data i r read
  exact ⟨by simp only [logical,Arena.project_lookup,hit,Option.map_some,fields],miss⟩

theorem Mounted.given (old : Mounted foreign x past a fee R n) (p : Point) :
    Mounted foreign (Tracked.input x p) past a fee R n := by
  have closed : Sealed foreign (Tracked.input x p) := by
    refine (old.closed.put (Arena.port 1) (v:=.scalar p.1) ?_).put (Arena.port 2) ?_
    all_goals intro i eq;contradiction
  refine ⟨closed,?_⟩
  rw [Tracked.logical_input]
  obtain ⟨frame,ext_,ready⟩ := old.ready
  exact ⟨frame,ext_,ready.entered p⟩

theorem entry_input (x : Tracked.Memory8) (p : Point) :
    entryState (Tracked.input x p)=enter (entryState x) p := by
  have same : (entryState (Tracked.input x p)).reg=(enter (entryState x) p).reg :=
    show (logical (Tracked.input x p)).reg=(enter (logical x) p).reg from
      congrArg PointerMachine.Store.reg (Tracked.logical_input x p)
  exact congrArg (fun g => PointerMachine.Store.mk g (entryState x).heap) same

theorem Mounted.edit {d₀ : Bool} (rates : Clocks) (big : 256≤j)
    (old : Mounted foreign x past a fee R n)
    (legal : (editOp d₀ p).legal (a.data.live ∪ R))
    (load_ : Load j (a.data.count+R.card) d₀)
    (lim : n+(pendingPoints a past).card+1≤2^(j+1))
    (room : Within j (editsCount d₀ (a.data.count+R.card))) :
    ∃t w,∃b : State hs baseHeap j,∃q future U l,
      (Reserve.call (Recover.edit d₀)).Runs (Tracked.input x p) t (38*w+9) (x.size+1+w) ∧
      Mounted foreign t future b q U l ∧
      b.data.live ∪ U=(editOp d₀ p).apply (a.data.live ∪ R) ∧
      b.data.count+U.card≤editsCount d₀ (a.data.count+R.card) ∧
      l+(pendingPoints b future).card≤n+(pendingPoints a past).card+2 ∧
      w+credit rates b q future U≤credit rates a fee past R+tariff rates hs j d₀ := by
  obtain ⟨frame,keys,ready⟩ := old.begin_
  obtain ⟨v,w,b,q,future,U,l,go,post,result,count,seen,paid⟩ :=
    ready.edit_runs rates big legal load_ lim room
  rw [←entry_input] at go
  obtain ⟨t,run,out⟩ := reserved (old.given p).closed go
    (show Component foreign v future b q U l from
      ⟨frame,(Finset.subset_insert ..).trans keys,post⟩)
  exact ⟨t,w,b,q,future,U,l,run,out,result,count,seen,paid⟩

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
