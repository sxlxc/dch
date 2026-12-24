module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaCall
import Mathlib.Tactic

/-! The input-facing contract depends only on the live points, suspended keys, insertion count and exponent. A legal insertion never needs a tree-height or packet-size premise. -/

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

open Mixed.Forest (Fits)
open DeferredEdits (suspended)
variable {S : Finset Point} {count : ℕ}

def Represents (hs : Merger.Spec ops rep φ C) (N M j count : ℕ)
    (R S : Finset Point) (cr : ℕ) (m : Core) : Prop :=
  ∃a : State hs baseHeap j, Model N M (j^4) a R cr m ∧ a.data.live=S ∧ a.data.count=count

def Enough (j count : ℕ) (R S : Finset Point) : SingleChart.Request → Prop
  | .edit false p => count+1≤2^(j+1) ∧ p∉R
  | .edit true _ => Fits j S.card count ∧ MassBound j count
  | _ => True

def advance (count : ℕ) : SingleChart.Request → ℕ
  | .edit false _ => count+1
  | _ => count

def suspendedAfter (R S : Finset Point) : SingleChart.Request → Finset Point
  | .edit true p => suspended (S.erase p) (Insert.insert p R)
  | _ => R

theorem allows (big : 256≤j) (a : State hs baseHeap j) (req : SingleChart.Request)
    (legal : req.legal a.data.live)
    (fit : Enough j a.data.count R a.data.live req) :
    ∃b, Handles big (j^4) a R b (suspendedAfter R a.data.live req) req ∧
      b.data.live=req.after a.data.live ∧ b.data.count=advance a.data.count req := by
  cases req with
  | vertical | contact => exact ⟨a,⟨rfl,rfl⟩,rfl,rfl⟩
  | edit del p =>
    cases del with
    | false =>
      have move : CascadeStep big (j^4) a R (false,p) _ R := .add p fit.1 legal fit.2
      exact ⟨_,move,move.effect⟩
    | true =>
      have move : CascadeStep big (j^4) a R (true,p) _ _ :=
        .erase p legal (fun _ _ =>
          ⟨fits_short a p legal big fit.1,massBound_weight a p legal big fit.2⟩)
      exact ⟨_,move,move.effect⟩

theorem Represents.size {m : Core} (ok : Represents hs N M j count R S cr m) :
    4*m.size≤cr := by
  obtain ⟨a,state,_⟩ := ok
  exact state.size

theorem Represents.first (hs : Merger.Spec ops rep φ C) (N M : ℕ) :
    ∃cr,Represents hs N M 256 0 ∅ ∅ cr ⟨fun _ => .nil,∅⟩ := by
  obtain ⟨cr,start⟩ := Model.first hs N M (256^4)
  exact ⟨cr,_,start,rfl,rfl⟩

theorem Represents.call (big : 256≤j)
    (req : SingleChart.Request) (s : Memory regs 10)
    (join : s.heap=region ∪ caller) (dis : region.Disjoint caller)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (ok : Represents hs N M j count R S cr ⟨s.extra,region⟩)
    (legal : req.legal S) (arg : req.input s) (fit : Enough j count R S req) :
    ∃t next credit cost ans,
      (req.routine kernel).Runs s t cost ((cr+charge hs N M j (j^4) req)/3+caller.keys.card) ∧
      t.heap=next ∪ caller ∧ next.Disjoint caller ∧
      Represents hs N M j (advance count req) (suspendedAfter R S req)
        (req.after S) credit ⟨t.extra,next⟩ ∧
      req.result S cr credit t ans ∧ cost+credit≤cr+charge hs N M j (j^4) req := by
  obtain ⟨a,old,rfl,rfl⟩ := ok
  obtain ⟨b,step,live,cnt⟩ := allows big a req legal fit
  obtain ⟨t,next,credit,cost,ans,run,heap,apart,done,reply,paid⟩ :=
    old.call req s join dis limit compareTime step arg
  exact ⟨t,next,credit,cost,ans,run,heap,apart,⟨b,done,live,cnt⟩,reply,paid⟩

def discard : Program :=
  .seq 0 ((ClearRegisters.code scratchList).code 0) (Arena.sweep arity 8)

theorem Represents.discard (ok : Represents hs N M j count R S cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller) :
    ∃t,Allocated.discard.Runs home t (cr+2*scratchList.length+2) home.size ∧
      t.heap=caller ∧ t.reg (Arena.head arity)=.nil := by
  obtain ⟨a,⟨past,fee,prior,_,rfl⟩,_⟩ := ok
  obtain ⟨ready,credit,_⟩ := enter_frame N M (j^4) prior join dis
  obtain ⟨t,free,heap,clear,_⟩ := ready.listed.dispose
  have init := ClearRegisters.runs home scratchList 0
  rw [←credit]
  exact ⟨t,(Routine.seq_runs 0 init free).mono (by unfold reserve;omega)
    (max_le le_rfl le_rfl),heap,clear⟩

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
