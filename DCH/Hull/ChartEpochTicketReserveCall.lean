module

public import DCH.Hull.ChartEpochTicketReserveSteps
import Mathlib.Tactic

/-! The cost, reply and renewed footprint refer to the same framed program run. -/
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

set_option maxRecDepth 6000
variable {budget cr : ℕ}



def advance (count : ℕ) : SingleChart.Request → ℕ
  | .edit d₀ _ => editsCount d₀ count
  | _ => count

def consumed (budget : ℕ) : SingleChart.Request → ℕ
  | .edit .. => budget+2
  | _ => budget

def Enough (j count budget : ℕ) : SingleChart.Request → Prop
  | .edit d₀ _ => budget+1≤2^(j+1) ∧ Within j (editsCount d₀ count)
  | _ => True

def charge (hs : Merger.Spec ops rep φ C) (j : ℕ) : SingleChart.Request → ℕ
  | .edit d₀ _ => shift+price hs j d₀
  | .vertical _ => shift+(readTime j+4)
  | .contact _ => shift+(touchTime j+4)

theorem Model.size {m : Core} (ok : Model hs j count budget S cr m) :
    4*m.size≤cr := by
  obtain ⟨a,past,cap,fee,R,n,_,_,rfl,_⟩ := ok
  simp only [reserve,payment,unpack,Finmap.keys_empty,Finset.card_empty,Nat.sub_zero]
  exact Nat.le_add_left ..

private theorem edit_space (u c h k w b f : ℕ) (linked : 4*u≤c)
    (paid : h+18*(38*w+9)+k≤c+f) :
    u+b+1+w≤(c+f)/3+b := by omega

private theorem look_space (u c b j : ℕ) (linked : 4*u≤c) :
    u+b+1+pathTime j≤(c+(shift+(readTime j+4)))/3+b := by
  unfold readTime
  rw [Nat.add_mul]
  omega

theorem Model.call (big : 256≤j) (req : SingleChart.Request) (s : Memory regs 10)
    (join : s.heap=region ∪ caller) (dis : region.Disjoint caller)
    (ok : Model hs j count budget S cr ⟨s.extra,region⟩)
    (legal : req.legal S) (arg : req.input s) (fit : Enough j count budget req) :
    ∃t next credit cost ans,
      (req.routine kernel).Runs s t cost ((cr+charge hs j req)/3+caller.keys.card) ∧
      t.heap=next ∪ caller ∧ next.Disjoint caller ∧
      Model hs j (advance count req) (consumed budget req) (req.after S) credit ⟨t.extra,next⟩ ∧
      req.result S cr credit t ans ∧ cost+credit≤cr+charge hs j req := by
  have sz : 4*region.keys.card≤cr := ok.size
  change Model hs j count budget S cr (localCore s region) at ok
  cases req with
  | edit d₀ p =>
    obtain ⟨t,next,credit,w,run,heap,sep,after,paid⟩ :=
      ok.modify (d₀:=d₀) (p:=p) big join dis arg legal fit.1 fit.2
    refine ⟨t,next,credit,_,none,run.mono le_rfl ?_,heap,sep,after,trivial,paid⟩
    exact edit_space _ _ _ _ _ _ _ sz paid
  | vertical x =>
    obtain ⟨t,ans,run,heap,after,reply,valid⟩ :=
      ok.vertical (slope:=x) big join dis arg
    exact ⟨t,region,cr,_,ans,run.mono le_rfl (look_space _ _ _ j sz),heap,dis,after,
      ⟨rfl,reply,valid⟩,(Nat.add_comm ..).le⟩
  | contact p =>
    obtain ⟨t,ans,run,heap,after,reply,valid⟩ :=
      ok.contact (p:=p) big join dis arg
    refine ⟨t,region,cr,_,ans,run.mono le_rfl ?_,heap,dis,after,
      ⟨rfl,reply,valid⟩,(Nat.add_comm ..).le⟩
    simp only [charge];omega

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
