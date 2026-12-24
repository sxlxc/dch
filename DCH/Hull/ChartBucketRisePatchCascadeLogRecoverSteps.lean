module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverModel
import Mathlib.Tactic

/-! Step the public program using only cardinality and rank budgets at deletion. -/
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
open SplitSession.Allocated.Marker (placed answered answered_reg answered_head query query_runs)
namespace Recover
variable {u v z : Machine} {S : Finset Point} {count time peak : ℕ}

namespace Framed
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

set_option maxRecDepth 6000
variable {budget cr : ℕ} {d₀ : Bool}

open Restoration (edits_mono)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
set_option maxHeartbeats 1300000

theorem Model.modify (big : 256≤j) (ok : Model hs j count budget S cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller)
    (arg : Argument (K:=regs) home p) (legal : (editOp d₀ p).legal S)
    (load_ : Load j count d₀)
    (lim : budget+1≤2^(j+1)) (room : Within j (editsCount d₀ count)) :
    ∃t next credit w,
      (kernel.edit d₀).Runs home t (shift+18*(38*w+9))
        (region.keys.card+caller.keys.card+1+w) ∧
      t.heap=next ∪ caller ∧ next.Disjoint caller ∧
      Model hs j (editsCount d₀ count) (budget+2) ((editOp d₀ p).apply S)
        credit (localCore t next) ∧
      shift+18*(38*w+9)+credit≤cr+(shift+price hs j d₀) := by
  obtain ⟨a,past,fee,R,n,old,rfl,rfl,cnt,m⟩ := ok
  obtain ⟨ready,eq,size⟩ := enter_frame old join dis
  obtain ⟨t,w,b,f,future,U,l,go,post,result,count_,seen,paid⟩ :=
    ready.edit big legal (load_.weaken cnt) (le_trans (Nat.add_le_add_right m 1) lim)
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
  obtain ⟨a,past,fee,R,n,old,rfl,rfl,cnt,m⟩ := id ok
  obtain ⟨ready,eq,size⟩ := enter_frame old join dis
  obtain ⟨x,y,xy,den,rfl⟩ := arg
  let q : Ratio := ⟨x,y,den⟩
  have served := ready.consult (x,y) SplitSession.maxRead (readTime j) (pathTime j)
    (DirectionalAnswer (a.data.live ∪ R) q.value)
  have call := served (by
    intro u frame prior inp
    obtain ⟨h,dis,chart,valid⟩ := prior.2
    obtain ⟨v,ans,go,heap,save,reply,result⟩ := SplitSession.read_max (u:=bank u)
      (SplitSession.usable (u:=bank u) chart.read) big q ⟨inp.1,inp.2⟩
    exact ⟨v,ans,go,heap,save,reply,Revived.directional chart.history prior.1 result⟩)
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
  obtain ⟨a,past,fee,R,n,old,rfl,rfl,cnt,m⟩ := id ok
  obtain ⟨ready,eq,size⟩ := enter_frame old join dis
  have served := ready.consult p SplitSession.touchRead (touchTime j) 0
    (ContactResult (a.data.live ∪ R) p)
  have call := served (by
    intro u frame prior inp
    obtain ⟨h,dis,chart,valid⟩ := prior.2
    obtain ⟨v,ans,go,heap,save,reply,result⟩ := SplitSession.read_contact (u:=bank u)
      (SplitSession.usable (u:=bank u) chart.read) big p ⟨inp.1,inp.2⟩
    exact ⟨v,ans,go,heap,save,reply,Revived.contact chart.history prior.1 result⟩)
  obtain ⟨t,ans,go,same,out,valid⟩ := call
  have same' : scrub t=scrub home := same.trans (by
    exact scrub_ext (dest:=scrub home) (home:=home) rfl (kept home .spine) (held home))
  rw [←size]
  exact ⟨t,ans,wrapped_runs _ arg go,(congrArg PointerMachine.Store.heap same').trans join,
    ok.unchanged same',out,valid⟩

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
