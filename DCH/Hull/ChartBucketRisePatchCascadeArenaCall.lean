module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaSteps
import Mathlib.Tactic

/-! The actual SingleChart call contract at a fixed exponent. Query returns preserve all credit. The only edit premise is the logical CascadeStep. -/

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

def Handles (big : 256≤j) (n : ℕ) (a : State hs baseHeap j) (R : Finset Point)
    (b : State hs baseHeap j) (T : Finset Point) : SingleChart.Request → Prop
  | .edit d p => CascadeStep big n a R (d,p) b T
  | _ => b=a ∧ T=R

def charge (hs : Merger.Spec ops rep φ C) (N M j n : ℕ) : SingleChart.Request → ℕ
  | .edit d _ => shift+price hs N M j n d
  | .vertical _ => shift+(readTime j+4)
  | .contact _ => shift+(touchTime j+4)

private theorem edit_space (u c h k w b f : ℕ) (linked : 4*u≤c)
    (paid : h+18*(38*w+9)+k≤c+f) :
    u+b+1+w≤(c+f)/3+b := by omega

private theorem look_space (u c b j : ℕ) (linked : 4*u≤c) :
    u+b+1+pathTime j≤(c+(shift+(readTime j+4)))/3+b := by
  unfold readTime
  rw [Nat.add_mul]
  omega



theorem Model.call
    (req : SingleChart.Request) (s : Memory regs 10)
    (join : s.heap=region ∪ caller) (dis : region.Disjoint caller)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (ok : Model N M n a R cr ⟨s.extra,region⟩)
    (step : Handles big n a R b T req) (arg : req.input s) :
    ∃t next credit cost ans,
      (req.routine kernel).Runs s t cost ((cr+charge hs N M j n req)/3+caller.keys.card) ∧
      t.heap=next ∪ caller ∧ next.Disjoint caller ∧
      Model N M n b T credit ⟨t.extra,next⟩ ∧
      req.result a.data.live cr credit t ans ∧ cost+credit≤cr+charge hs N M j n req := by
  have sz : 4*region.keys.card≤cr := ok.size
  change Model N M n a R cr (localCore s region) at ok
  cases req with
  | edit d p =>
    obtain ⟨t,next,credit,w,run,heap,sep,after,paid⟩ :=
      ok.modify (del:=d) (p:=p) join dis limit compareTime arg step
    refine ⟨t,next,credit,_,none,run.mono le_rfl ?_,heap,sep,after,trivial,paid⟩
    exact edit_space _ _ _ _ _ _ _ sz paid
  | vertical x =>
    obtain ⟨rfl,rfl⟩ := step
    obtain ⟨t,ans,run,heap,after,reply,valid⟩ := ok.vertical (slope:=x) big join dis arg
    exact ⟨t,region,cr,_,ans,run.mono le_rfl (look_space _ _ _ j sz),heap,dis,after,
      ⟨rfl,reply,valid⟩,(Nat.add_comm ..).le⟩
  | contact p =>
    obtain ⟨rfl,rfl⟩ := step
    obtain ⟨t,ans,run,heap,after,reply,valid⟩ := ok.contact (p:=p) big join dis arg
    refine ⟨t,region,cr,_,ans,run.mono le_rfl ?_,heap,dis,after,
      ⟨rfl,reply,valid⟩,(Nat.add_comm ..).le⟩
    simp only [charge];omega

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
