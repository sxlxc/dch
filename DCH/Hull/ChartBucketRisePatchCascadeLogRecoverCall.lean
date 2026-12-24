module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverSteps
import Mathlib.Tactic

/-! The framed program accepts all legal revivals and preserves its public representation. -/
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
variable {budget cr : ℕ}



def advance (count : ℕ) : SingleChart.Request → ℕ
  | .edit d₀ _ => editsCount d₀ count
  | _ => count

def consumed (budget : ℕ) : SingleChart.Request → ℕ
  | .edit .. => budget+2
  | _ => budget

def Enough (j count budget : ℕ) : SingleChart.Request → Prop
  | .edit d₀ _ => Load j count d₀ ∧ budget+1≤2^(j+1) ∧ Within j (editsCount d₀ count)
  | _ => True

def charge (hs : Merger.Spec ops rep φ C) (j : ℕ) : SingleChart.Request → ℕ
  | .edit d₀ _ => shift+price hs j d₀
  | .vertical _ => shift+(readTime j+4)
  | .contact _ => shift+(touchTime j+4)

theorem Model.size {m : Core} (ok : Model hs j count budget S cr m) :
    4*m.size≤cr := by
  obtain ⟨a,past,fee,R,n,_,_,rfl,_⟩ := ok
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
      ok.modify (d₀:=d₀) (p:=p) big join dis arg legal fit.1 fit.2.1 fit.2.2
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


def discard : Program :=
  .seq 0 ((ClearRegisters.code scratchList).code 0) (Arena.sweep arity 8)

variable {budget cr : ℕ}

theorem Model.discard (ok : Model hs j count budget S cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller) :
    ∃t,Framed.discard.Runs home t (cr+2*scratchList.length+2) home.size ∧
      t.heap=caller ∧ t.reg (Arena.head arity)=.nil := by
  obtain ⟨a,past,fee,R,n,prior,rfl,rfl,cnt,lim⟩ := ok
  obtain ⟨ready,credit,_⟩ := enter_frame prior join dis
  obtain ⟨t,free,heap,clear,_⟩ := ready.listed.dispose
  have init := ClearRegisters.runs home scratchList 0
  rw [←credit]
  exact ⟨t,(Routine.seq_runs 0 init free).mono (by unfold reserve;omega)
    (max_le le_rfl le_rfl),heap,clear⟩

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
