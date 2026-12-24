module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaModel
import Mathlib.Tactic

/-! A single fixed register file hosts both kinds of query and the two update paths, including all page splits. -/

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

namespace SplitSession.Allocated
variable {u v : Desk} {foreign outside : Finset ℕ}
open Buckets.Renew (width)
variable {x y : Local}
open Sentinels.Symbolic.RecordKeys
variable {caller new_ region : Rows 10} {home dest base₀ : Home}
variable {cr : ℕ}

open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open Parametric.Outer Kinetic.Tournament

theorem Model.modify (ok : Model N M n a R cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (arg : Argument (K:=regs) home p) (step : CascadeStep big n a R (del,p) b T) :
    ∃t next credit w,
      (kernel.edit del).Runs home t (shift+18*(38*w+9))
        (region.keys.card+caller.keys.card+1+w) ∧
      t.heap=next ∪ caller ∧ next.Disjoint caller ∧
      Model N M n b T credit (localCore t next) ∧
      shift+18*(38*w+9)+credit≤cr+(shift+price hs N M j n del) := by
  obtain ⟨past,fee,old,scope,rfl⟩ := ok
  obtain ⟨ready,eq,size⟩ := enter_frame N M n old join dis
  obtain ⟨t,fresh,q,w,go,post,safe,paid⟩ :=
    (ready.given p).edit limit compareTime scope (Allocated.given _ _) step
  obtain ⟨next,heap,sep,model⟩ := leave_frame N M n post safe
  have fund : reserve N M n (input (scrub home) p) caller past a fee =
      reserve N M n (scrub home) caller past a fee := rfl
  rw [fund,eq] at paid
  rw [←size]
  exact ⟨t,next,_,w,wrapped_runs _ arg go,heap,sep,model,by omega⟩

theorem Model.vertical (big : 256≤j) (ok : Model N M n a R cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller)
    {slope : ℝ} (arg : SlopeArg (K:=regs) home slope) :
    ∃t ans,kernel.vertical.Runs home t (shift+(readTime j+4))
        (region.keys.card+caller.keys.card+1+pathTime j) ∧
      t.heap=region ∪ caller ∧ Model N M n a R cr (localCore t region) ∧
      PointReply (K:=regs) t ans ∧ DirectionalAnswer a.data.live slope ans := by
  obtain ⟨past,fee,old,_,_⟩ := id ok
  obtain ⟨ready,eq,size⟩ := enter_frame N M n old join dis
  obtain ⟨x,y,xy,den,rfl⟩ := arg
  let q : Ratio := ⟨x,y,den⟩
  have served := ready.consult (x,y) maxRead (readTime j) (pathTime j)
    (DirectionalAnswer (a.data.live) q.value)
  have call := served (by
    intro u frame prior inp
    exact read_max (usable prior) big q inp)
  obtain ⟨t,ans,go,same,out,valid⟩ := call
  have same' : scrub t=scrub home := same.trans (by
    exact scrub_ext (dest:=scrub home) (home:=home) rfl (kept home .spine) (held home))
  rw [←size]
  exact ⟨t,ans,wrapped_runs _ xy go,(congrArg PointerMachine.Store.heap same').trans join,
    ok.unchanged same',out,valid⟩

theorem Model.contact (big : 256≤j) (ok : Model N M n a R cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller)
    (arg : Argument (K:=regs) home p) :
    ∃t ans,kernel.contact.Runs home t (shift+(touchTime j+4))
        (region.keys.card+caller.keys.card+1+0) ∧
      t.heap=region ∪ caller ∧ Model N M n a R cr (localCore t region) ∧
      PointReply (K:=regs) t ans ∧ ContactResult a.data.live p ans := by
  obtain ⟨past,fee,old,_,_⟩ := id ok
  obtain ⟨ready,eq,size⟩ := enter_frame N M n old join dis
  have served := ready.consult p touchRead (touchTime j) 0
    (ContactResult (a.data.live) p)
  have call := served (by
    intro u frame prior inp
    exact read_contact (usable prior) big p inp)
  obtain ⟨t,ans,go,same,out,valid⟩ := call
  have same' : scrub t=scrub home := same.trans (by
    exact scrub_ext (dest:=scrub home) (home:=home) rfl (kept home .spine) (held home))
  rw [←size]
  exact ⟨t,ans,wrapped_runs _ arg go,(congrArg PointerMachine.Store.heap same').trans join,
    ok.unchanged same',out,valid⟩

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
