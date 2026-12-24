module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaRate
import Mathlib.Tactic

/-! An invocation supplies its argument through the first two public ports. All private registers and every owned row flow directly to the next invocation. -/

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

theorem admissible {req : Request} {xs : List Request}
    (ok : Input j S R count (updates (req::xs))) :
    req.legal S ∧ Enough j count R S req ∧
      Input j (req.after S) (suspendedAfter R S req) (advance count req) (updates xs) := by
  cases req with
  | vertical | contact => exact ⟨trivial,trivial,ok⟩
  | edit d p =>
    cases d with
    | false => exact ⟨ok.1,⟨ok.2.1,ok.2.2.1⟩,ok.2.2.2⟩
    | true => exact ⟨ok.1,⟨ok.2.1,ok.2.2.1⟩,ok.2.2.2⟩

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
