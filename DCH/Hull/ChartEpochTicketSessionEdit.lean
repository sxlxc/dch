module

public import DCH.Hull.ChartEpochTicketReadPorts
public import DCH.Hull.ChartEpochTicketTreeCount
import Mathlib.Tactic

/-! Install the edit programs in the persistent registers of the query machine. -/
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


open VerticalFold (SmallReply smallPort)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open Incremental.ResidentBase (Image)
variable {cap fee : ℕ} {roots : Shape j}


open LowHistory (Request)
open Parametric.Outer Kinetic.Tournament

namespace Mixed.Forest
namespace Session
variable {u v y : DeskState} {S : Finset Point} {w peak : ℕ}

def enter (u : DeskState) (p : Point) : DeskState :=
  (u.put (port 1) (.scalar p.1)).put (port 2) (.scalar p.2)

theorem enter_arg (u : DeskState) (p : Point) : Argument (enter u p) p := by
  change (enter u p).reg (port 1)=_ ∧ (enter u p).reg (port 2)=_
  simp [enter,Store.put,show port (K:=(width+105)+26) 1 ≠ port 2 by decide]

theorem kept (u : DeskState) (p : Point) :
    (inside (enter u p)).extra=(inside u).extra := by
  funext i
  have ne (b : Fin 9) : ChartIndex.persistent 26 i≠port b := by
    intro eq
    have h := congrArg Fin.val eq
    simp [ChartIndex.persistent,port] at h
    omega
  simp only [inside_extra,ChartIndex.retained,enter,Store.put,Function.update_of_ne (ne _)]

private theorem projected (u : DeskState) (i : Fin 9) (x : Word) :
    inside (u.put (port i) x)=(inside u).put (port i) x := by
  let e := editLayout (width+105) 26
  have eq : (inside (u.put (port i) x)).reg=((inside u).put (port i) x).reg := by
    funext r
    change Function.update u.reg (e (port i)) x (e r)=Function.update (inside u).reg (port i) x r
    by_cases same : r=port i
    · subst r;rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne (e.injective.ne same),Function.update_of_ne same]
    rfl
  exact congrArg (fun r => Store.mk r u.heap) eq

theorem convert (u : DeskState) (p : Point) :
    inside (enter u p)=nextRequest (inside u) p := by
  rw [enter,projected,projected];rfl

def writeWith (prog : Update) (d : Bool) := RegisterMap.program (prog d) (editLayout (width+105) 26)

abbrev write := writeWith edit

theorem written (run : (edit right).Runs (nextRequest (inside u) p) t w peak)
    (out : RootedChart hs j t frame roots a cap fee) :
    ∃v,(write right).Runs (enter u p) v w peak ∧ RootedChart hs j (inside v) frame roots a cap fee := by
  rw [←convert] at run
  obtain ⟨v,go,heap,regs⟩ := ChartIndex.edit_runs (edit right) (enter u p) run
  exact ⟨v,go,out.change heap regs⟩

end Session
end Mixed.Forest

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
