module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverRate
import Mathlib.Tactic

/-! Execute requests in order and account for dictionary entries by edit count. -/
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
def updates : List Request → List LowHistory.Request
  | [] => []
  | .edit d p::xs => (d,p)::updates xs
  | _::xs => updates xs

def pair : Request → Point
  | .edit _ p | .contact p => p
  | .vertical slope => (slope,1)

def present (req : Request) (m : Core) (caller : Rows 10) : Memory regs 10 :=
  let init : PointerMachine.Store 9 10 := ⟨fun _ => .nil,m.heap ∪ caller⟩
  (((init.put 1 (.scalar (pair req).1)).put 2 (.scalar (pair req).2))).extend m.reg

theorem present_private (req : Request) (m : Core) (caller : Rows 10) :
    localCore (present req m caller) m.heap=m := by
  have h : (present req m caller).extra=m.reg := by
    funext i
    simp [present,PointerMachine.Store.extra,PointerMachine.Store.extend]
  exact congrArg (fun f => PointerMachine.Store.mk f m.heap) h

theorem present_arg (req : Request) (m : Core) (caller : Rows 10) :
    req.input (present req m caller) := by
  have arg : Argument (present req m caller) (pair req) := by
    simp [Argument,Pair,present,Store.base,Store.put,Store.extend]
  cases req with
  | edit | contact => exact arg
  | vertical slope => exact ⟨slope,1,arg,zero_lt_one,div_one _⟩

def editCost (k : ℕ) : Request → ℕ
  | .edit .. => k
  | _ => 0

def queryBound (j k : ℕ) : Request → Prop
  | .edit .. => True
  | _ => k≤queryRate*(j+1)

/-- A trace records the actual ten-field calls. The sum parameter counts edit
instructions only. Each query has its own worst-case bound. -/
inductive Calls (j peak : ℕ) (caller : Rows 10) :
    Finset Point → Core → Core → ℕ → List Request → Prop where
  | done {S : Finset Point} {m : Core} (dis : m.heap.Disjoint caller) (small : m.size+caller.keys.card≤peak) :
      Calls j peak caller S m m 0 []
  | step {S : Finset Point} {m z : Core} {k w : ℕ} {ans : Option Point} {xs : List Request} {req : Request} {t : Memory regs 10} {next : Rows 10}
      (dis : m.heap.Disjoint caller) (legal : req.legal S)
      (run : (req.routine kernel).Runs (present req m caller) t k peak)
      (join : t.heap=next ∪ caller)
      (reply : req.result S 0 0 t ans) (query : queryBound j k req)
      (tail : Calls j peak caller (req.after S) (localCore t next) z w xs) :
      Calls j peak caller S m z (editCost k req+w) (req::xs)

def Room (j count budget : ℕ) (xs : List Request) :=
  count+(updates xs).length≤2^(j+1) ∧ budget+2*(updates xs).length≤2^(j+1)

theorem admissible (ok : Legal j S count (updates (req::xs)))
    (room : Room j count budget (req::xs)) :
    req.legal S ∧ Enough j count budget req ∧
      Legal j (req.after S) (advance count req) (updates xs) ∧
      Room j (advance count req) (consumed budget req) xs := by
  cases req with
  | vertical | contact => exact ⟨trivial,trivial,ok,room⟩
  | edit d p =>
    rw [updates,Legal] at ok
    simp only [Room,updates,List.length_cons] at room
    refine ⟨ok.1,⟨ok.2.1,by omega,?_⟩,ok.2.2,?_⟩
    · unfold Within editsCount;split <;> omega
    simp only [Room,advance,consumed,editsCount]
    split <;> omega

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
