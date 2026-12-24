module

public import DCH.Hull.ChartEpochTicketReserveModel
import Mathlib.Tactic

/-! Each operation accepts arbitrary frames and leaves a reusable single-chart representation. -/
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
variable {budget cr : ℕ} {d₀ : Bool}

theorem Model.modify (big : 256≤j) (ok : Model hs j count budget S cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller)
    (arg : Argument (K:=regs) home p) (legal : (editOp d₀ p).legal S)
    (lim : budget+1≤2^(j+1)) (room : Within j (editsCount d₀ count)) :
    ∃t next credit w,
      (kernel.edit d₀).Runs home t (shift+18*(38*w+9))
        (region.keys.card+caller.keys.card+1+w) ∧
      t.heap=next ∪ caller ∧ next.Disjoint caller ∧
      Model hs j (editsCount d₀ count) (budget+2) ((editOp d₀ p).apply S)
        credit (localCore t next) ∧
      shift+18*(38*w+9)+credit≤cr+(shift+price hs j d₀) := by
  obtain ⟨a,past,cap,fee,R,n,old,rfl,rfl,cnt,m⟩ := ok
  obtain ⟨ready,eq,size⟩ := enter_frame old join dis
  obtain ⟨t,w,b,k,f,future,U,l,go,post,result,count_,seen,paid⟩ :=
    ready.edit big legal (le_trans (Nat.add_le_add_right m 1) lim)
      (room.weaken (edits_mono d₀ cnt))
  obtain ⟨next,heap,sep,model⟩ := leave_frame post (count_.trans (edits_mono d₀ cnt))
    (seen.trans (Nat.add_le_add_right m 2))
  rw [result] at model
  rw [eq] at paid
  rw [←size]
  exact ⟨t,next,_,w,wrapped_runs _ arg go,heap,sep,model,by omega⟩

theorem Model.vertical (big : 256≤j) (ok : Model hs j count budget S cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller)
    {slope : ℝ} (arg : SlopeArg (K:=regs) home slope) :
    ∃t ans,kernel.vertical.Runs home t (shift+(readTime j+4))
        (region.keys.card+caller.keys.card+1+pathTime j) ∧
      t.heap=region ∪ caller ∧ Model hs j count budget S cr (localCore t region) ∧
      PointReply (K:=regs) t ans ∧ DirectionalAnswer S slope ans := by
  obtain ⟨a,past,cap,fee,R,n,old,rfl,rfl,cnt,m⟩ := id ok
  obtain ⟨ready,eq,size⟩ := enter_frame old join dis
  obtain ⟨x,y,xy,den,rfl⟩ := arg
  let q : Ratio := ⟨x,y,den⟩
  have served := ready.consult (x,y) readMax (readTime j) (pathTime j)
    (DirectionalAnswer (a.data.live ∪ R) q.value)
  have call := served (by
    intro u frame prior inp
    obtain ⟨h,dis,chart,valid⟩ := prior.2
    exact Revived.read_max (u:=bank u) chart prior.1 big q ⟨inp.1,inp.2⟩)
  obtain ⟨t,ans,go,same,out,valid⟩ := call
  have same' : scrub t=scrub home := same.trans (by
    exact scrub_ext (dest:=scrub home) (home:=home) rfl (kept home .spine) (held home))
  rw [←size]
  exact ⟨t,ans,wrapped_runs _ xy go,(congrArg PointerMachine.Store.heap same').trans join,
    ok.unchanged same',out,valid⟩

theorem Model.contact (big : 256≤j) (ok : Model hs j count budget S cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller)
    (arg : Argument (K:=regs) home p) :
    ∃t ans,kernel.contact.Runs home t (shift+(touchTime j+4))
        (region.keys.card+caller.keys.card+1+0) ∧
      t.heap=region ∪ caller ∧ Model hs j count budget S cr (localCore t region) ∧
      PointReply (K:=regs) t ans ∧ ContactResult S p ans := by
  obtain ⟨a,past,cap,fee,R,n,old,rfl,rfl,cnt,m⟩ := id ok
  obtain ⟨ready,eq,size⟩ := enter_frame old join dis
  have served := ready.consult p readContact (touchTime j) 0
    (ContactResult (a.data.live ∪ R) p)
  have call := served (by
    intro u frame prior inp
    obtain ⟨h,dis,chart,valid⟩ := prior.2
    exact Revived.read_contact (u:=bank u) chart prior.1 big p ⟨inp.1,inp.2⟩)
  obtain ⟨t,ans,go,same,out,valid⟩ := call
  have same' : scrub t=scrub home := same.trans (by
    exact scrub_ext (dest:=scrub home) (home:=home) rfl (kept home .spine) (held home))
  rw [←size]
  exact ⟨t,ans,wrapped_runs _ arg go,(congrArg PointerMachine.Store.heap same').trans join,
    ok.unchanged same',out,valid⟩

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
