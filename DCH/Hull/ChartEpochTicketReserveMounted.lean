module

public import DCH.Hull.ChartEpochTicketReserveComponent
import Mathlib.Tactic

/-! Carry the represented chart through an arbitrary reserving edit. -/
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
open Slot.Primary.Lift hiding Host logical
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


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Parametric.Outer Kinetic.Tournament
open TicketTree (Wide)
open TicketTree.Flags (Status flags)
open Merger.Physical.BridgeCode (Script Atom assign load)
namespace Restoration
variable {past : Archived rep j} {R : Finset Point} {ps : List Point}
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request issued)
open Mixed.Forest.Session (Action updates)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}




namespace LocalArena
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

structure Mounted (foreign : Finset ℕ) (x : Tracked.Memory8) (past : Archived rep j)
    (a : State hs baseHeap j) (cap fee : ℕ) (R : Finset Point) (n : ℕ) : Prop where
  closed : Sealed foreign x
  ready : Component foreign (logical x) past a cap fee R n

theorem Mounted.begin_ (old : Mounted foreign x past a cap fee R n) :
    Component (Insert.insert (Reserve.high x.heap) foreign) (entryState x) past a cap fee R n := by
  refine old.ready.transfer (held_of_reg rfl) (Reserve.entry_guard old.closed).live ?_
  intro i off r rd
  have mem : i∈x.heap.keys := by
    simpa only [logical,Arena.project_keys] using
      (show i∈(logical x).heap.keys from Finmap.mem_of_lookup_eq_some rd)
  have ne : i≠Reserve.high x.heap := fun e => Reserve.missing le_rfl (e ▸ mem)
  exact ⟨(Finmap.lookup_insert_of_ne _ ne).trans rd,by simpa [off] using ne⟩

theorem reserved {P : Code} {time peak : ℕ} (old : Sealed foreign x)
    (go : P.Runs (entryState x) u time peak) (out : Component foreign u past a cap fee R n) :
    ∃t,(Reserve.call P).Runs x t (38*time+9) (x.size+1+time) ∧
      Mounted foreign t past a cap fee R n := by
  obtain ⟨t,b,run,view⟩ := Reserve.call_runs P (Reserve.entry_guard old)
    (Finset.mem_insert_self ..) go
  have local_ := old.runs (Reserve.growing_call P) run
  refine ⟨t,run,local_,out.transfer (held_of_reg (funext view.ports)) ?_ ?_⟩
  · simpa only [logical,Arena.project_keys] using local_.valid
  intro i miss r read
  obtain ⟨v,hit,fields⟩ := view.shape.data i r read
  exact ⟨by simp only [logical,Arena.project_lookup,hit,Option.map_some,fields],miss⟩

theorem Mounted.given (old : Mounted foreign x past a cap fee R n) (p : Point) :
    Mounted foreign (Tracked.input x p) past a cap fee R n := by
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

theorem Mounted.edit {d₀ : Bool} (rates : Rates) (big : 256≤j)
    (old : Mounted foreign x past a cap fee R n)
    (legal : (editOp d₀ p).legal (a.data.live ∪ R))
    (lim : n+(pendingPoints a past).card+1≤2^(j+1))
    (room : Within j (editsCount d₀ (a.data.count+R.card))) :
    ∃t w,∃b : State hs baseHeap j,∃m q future U l,
      (Reserve.call (Restoration.edit d₀)).Runs (Tracked.input x p) t (38*w+9) (x.size+1+w) ∧
      Mounted foreign t future b m q U l ∧
      b.data.live ∪ U=(editOp d₀ p).apply (a.data.live ∪ R) ∧
      b.data.count+U.card≤editsCount d₀ (a.data.count+R.card) ∧
      l+(pendingPoints b future).card≤n+(pendingPoints a past).card+2 ∧
      w+credit rates b q future U≤credit rates a fee past R+tariff rates hs j d₀ := by
  obtain ⟨frame,keys,ready⟩ := old.begin_
  obtain ⟨v,w,b,m,q,future,U,l,go,post,result,count,seen,paid⟩ :=
    ready.edit_runs rates big legal lim room
  rw [←entry_input] at go
  obtain ⟨t,run,out⟩ := reserved (old.given p).closed go
    (show Component foreign v future b m q U l from
      ⟨frame,(Finset.subset_insert ..).trans keys,post⟩)
  exact ⟨t,w,b,m,q,future,U,l,run,out,result,count,seen,paid⟩

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
