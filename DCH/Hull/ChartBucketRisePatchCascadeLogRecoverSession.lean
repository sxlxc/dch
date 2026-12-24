module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverTrace
import Mathlib.Tactic

/-! Run any admissible mixed session, including reinsertions of previously hidden entries. -/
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
variable {m : Core} {budget cr : ℕ} {caller : Rows 10}
open SingleChart (Request)
variable {req : Request} {xs : List Request}

private theorem invoice {credit k : ℕ} {ans : Option Point} {t : Memory regs 10}
    (reply : req.result S cr credit t ans) (paid : k+credit≤cr+charge hs j req)
    (xs : List Request) :
    req.result S 0 0 t ans ∧ queryBound j k req ∧
      charge hs j req≤editRate hs*Mutable.bill j (updates (req::xs))+queryRate*(j+1) ∧
      editCost k req+credit+editRate hs*Mutable.bill j (updates xs)≤
        cr+editRate hs*Mutable.bill j (updates (req::xs)) := by
  cases req with
  | edit d p =>
    have bound := charge_edit hs j d p
    rw [show Mutable.bill j (updates (.edit d p::xs))=quota j d+Mutable.bill j (updates xs) from rfl,Nat.mul_add]
    exact ⟨trivial,trivial,by omega,by rw [editCost];omega⟩
  | vertical slope =>
    have bound := charge_vertical hs j slope
    obtain ⟨rfl,out,correct⟩ := reply
    exact ⟨⟨rfl,out,correct⟩,by change k≤queryRate*(j+1);omega,bound.trans (Nat.le_add_left ..),
      by simp [editCost,updates]⟩
  | contact p =>
    have bound := charge_contact hs j p
    obtain ⟨rfl,out,correct⟩ := reply
    exact ⟨⟨rfl,out,correct⟩,by change k≤queryRate*(j+1);omega,bound.trans (Nat.le_add_left ..),
      by simp [editCost,updates]⟩

private theorem effect (req : Request) (S : Finset Point) (count : ℕ) (xs : List Request) :
    LowHistory.result S (updates (req::xs))=LowHistory.result (req.after S) (updates xs) ∧
    LowHistory.issued count (updates (req::xs))=
      LowHistory.issued (advance count req) (updates xs) := by
  cases req with
  | edit d p => cases d <;> exact ⟨rfl,rfl⟩
  | vertical | contact => exact ⟨rfl,rfl⟩

theorem Model.session (big : 256≤j)
    (old : Model hs j count budget S cr m) (dis : m.heap.Disjoint caller)
    (ok : Legal j S count (updates xs)) (space : Room j count budget xs)
    (room : cr+editRate hs*Mutable.bill j (updates xs)+queryRate*(j+1)+caller.keys.card≤peak) :
    ∃out fee time, Calls j peak caller S m out time xs ∧ out.heap.Disjoint caller ∧
      Model hs j (LowHistory.issued count (updates xs)) (budget+2*(updates xs).length)
        (LowHistory.result S (updates xs)) fee out ∧
      time+fee≤cr+editRate hs*Mutable.bill j (updates xs) := by
  induction xs generalizing count m cr budget S with
  | nil =>
    have size := old.size
    exact ⟨m,cr,0,.done dis (by omega),dis,old,by omega⟩
  | cons req xs ih =>
    obtain ⟨legal,enough,tail,rem⟩ := admissible ok space
    let s := present req m caller
    have entry : Model hs j count budget S cr (localCore s m.heap) := by
      rw [show localCore s m.heap=m from present_private req m caller]
      exact old
    obtain ⟨t,next,credit,k,ans,run,join,apart,after,reply,paid⟩ :=
      entry.call big req s (region:=m.heap) rfl dis legal
        (present_arg req m caller) enough
    obtain ⟨out,qry,allow,bound⟩ := invoice reply paid xs
    obtain ⟨last,fee,time,seq,sep,final_,cost⟩ :=
      ih (m:=localCore t next) after apart tail rem (by omega)
    rw [(effect req S count xs).1,(effect req S count xs).2]
    have eq : budget+2*(updates (req::xs)).length=
        consumed budget req+2*(updates xs).length := by
      cases req <;> simp only [updates,consumed,List.length_cons]
      omega
    rw [eq]
    exact ⟨last,fee,_,.step dis legal (run.mono le_rfl (by omega)) join out qry seq,sep,
      final_,by omega⟩

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
