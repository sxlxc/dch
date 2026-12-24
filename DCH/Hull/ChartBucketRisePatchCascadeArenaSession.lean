module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaTrace
import Mathlib.Tactic

/-! Simulate an arbitrary mixed history on the tracked heap. The bound counts the update quota once and allows any number of queries. -/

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
variable {m : Core} {count : ℕ} {S : Finset Point}
open SingleChart (Request)
variable {req : Request} {xs : List Request} {peak : ℕ}

private theorem invoice {credit k : ℕ} {ans : Option Point} {t : Memory regs 10}
    (reply : req.result S cr credit t ans) (paid : k+credit≤cr+charge hs N M j (j^4) req)
    (xs : List Request) :
    req.result S 0 0 t ans ∧ queryBound j k req ∧
      charge hs N M j (j^4) req≤editRate hs N M*bill j (updates (req::xs))+queryRate*(j+1) ∧
      editCost k req+credit+editRate hs N M*bill j (updates xs)≤
        cr+editRate hs N M*bill j (updates (req::xs)) := by
  cases req with
  | edit d p =>
    have bound := charge_edit hs N M j d p
    rw [show bill j (updates (.edit d p::xs))=quota j d+bill j (updates xs) from rfl,Nat.mul_add]
    exact ⟨trivial,trivial,by omega,by rw [editCost];omega⟩
  | vertical slope =>
    have bound := charge_vertical hs N M j slope
    obtain ⟨rfl,out,correct⟩ := reply
    exact ⟨⟨rfl,out,correct⟩,by change k≤queryRate*(j+1);omega,bound.trans (Nat.le_add_left ..),
      by simp [editCost,updates]⟩
  | contact p =>
    have bound := charge_contact hs N M j p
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

theorem Represents.session (big : 256≤j)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Represents hs N M j count R S cr m) (dis : m.heap.Disjoint caller)
    (ok : Input j S R count (updates xs))
    (room : cr+editRate hs N M*bill j (updates xs)+queryRate*(j+1)+caller.keys.card≤peak) :
    ∃out fee T time, Calls j peak caller S m out time xs ∧ out.heap.Disjoint caller ∧
      Represents hs N M j (LowHistory.issued count (updates xs)) T
        (LowHistory.result S (updates xs)) fee out ∧
      time+fee≤cr+editRate hs N M*bill j (updates xs) := by
  induction xs generalizing count m cr R S with
  | nil =>
    have size := old.size
    exact ⟨m,cr,R,0,.done dis (by omega),dis,old,by omega⟩
  | cons req xs ih =>
    obtain ⟨legal,enough,tail⟩ := admissible ok
    let s := present req m caller
    have entry : Represents hs N M j count R S cr (localCore s m.heap) := by
      rw [show localCore s m.heap=m from present_private req m caller]
      exact old
    obtain ⟨t,next,credit,k,ans,run,join,apart,after,reply,paid⟩ :=
      entry.call big req s (region:=m.heap) rfl dis limit compareTime legal
        (present_arg req m caller) enough
    obtain ⟨out,qry,allow,bound⟩ := invoice reply paid xs
    obtain ⟨last,fee,T,time,seq,sep,final_,cost⟩ :=
      ih (m:=localCore t next) after apart tail (by omega)
    rw [(effect req S count xs).1,(effect req S count xs).2]
    exact ⟨last,fee,T,_,.step dis legal (run.mono le_rfl (by omega)) join out qry seq,sep,
      final_,by omega⟩

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
