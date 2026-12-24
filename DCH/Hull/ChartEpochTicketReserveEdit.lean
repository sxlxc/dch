module

public import DCH.Hull.ChartEpochTicketReserveHome
import Mathlib.Tactic

/-! A framed edit whose potential pays for the final sweep. -/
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

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

def input (home : Home) (p : Point) :=
  (home.put (Arena.port (Arena.port (1 : Fin total))) (.scalar p.1)).put
    (Arena.port (Arena.port (2 : Fin total))) (.scalar p.2)

theorem logical_input (home : Home) (p : Point) :
    logical (input home p)=Tracked.input (logical home) p := by
  have put (s : Home) (d : Fin arity) (w : Word) :
      logical (s.put (Arena.port d) w)=(logical s).put d w := by
    simp only [logical,Store.put]
    congr 1
    funext i
    by_cases h : i=d
    · subst i;simp
    simp [h,Arena.port]
  rw [input,put,put];rfl

theorem Resident.given (old : Resident home caller past a cap fee R n) (p : Point) :
    Resident (input home p) caller past a cap fee R n := by
  refine ⟨(old.listed.put _ _ (Protection.scalar_avoids _ _)).put _ _
    (Protection.scalar_avoids _ _),?_⟩
  rw [logical_input];exact old.ready.given _

open Tracked.Rebuild (locked lower)

def reserve (s : Home) (frame : Rows 10) (past : Archived rep j)
    (a : State hs baseHeap j) (fee : ℕ) (R : Finset Point) :=
  688*(credit measured a fee past R-locked hs j)+payment s frame

def price (hs : Merger.Spec ops rep φ C) (j : ℕ) (d₀ : Bool) :=
  688*tariff measured hs j d₀+166

def edit (d₀ : Bool) : Program := Arena.program (Reserve.call (Restoration.edit d₀))

theorem Resident.edit {d₀ : Bool} (big : 256≤j)
    (old : Resident home caller past a cap fee R n)
    (legal : (editOp d₀ p).legal (a.data.live ∪ R))
    (lim : n+(pendingPoints a past).card+1≤2^(j+1))
    (room : Within j (editsCount d₀ (a.data.count+R.card))) :
    ∃t w,∃b : State hs baseHeap j,∃m q future U l,
      (LocalArena.edit d₀).Runs (input home p) t (18*(38*w+9)) (home.size+1+w) ∧
      Resident t caller future b m q U l ∧
      b.data.live ∪ U=(editOp d₀ p).apply (a.data.live ∪ R) ∧
      b.data.count+U.card≤editsCount d₀ (a.data.count+R.card) ∧
      l+(pendingPoints b future).card≤n+(pendingPoints a past).card+2 ∧
      18*(38*w+9)+reserve t caller future b q U≤reserve home caller past a fee R+price hs j d₀ := by
  obtain ⟨v,w,b,m,q,future,U,l,go,post,result,count,seen,paid⟩ :=
    old.ready.edit measured big legal lim room
  rw [←logical_input,logical_size] at go
  obtain ⟨t,run,eq,spine⟩ := (old.given p).listed.edit go
  refine ⟨t,w,b,m,q,future,U,l,run,⟨spine,eq.symm ▸ post⟩,result,count,seen,?_⟩
  have low := lower big a fee past R
  have high := lower big b q future U
  have size := run.output_size
  have le := old.listed.card
  unfold reserve price payment
  omega

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
