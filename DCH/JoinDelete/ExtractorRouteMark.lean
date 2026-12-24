module

public import DCH.JoinDelete.ExtractorRouteSignals
import Mathlib.Tactic

/-! Read the old root flag and mark the base. The return word selects either a null reply or the same point's visible descent. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

open Paper.Refresh
open LocatorStack (Stack BatchFrame)
variable {F R U : Finset Point} {slots : Point → List ℕ} {l₀ j : ℕ} {sd : Bool}
  {src dst : Entry} {live : Point → Bool} {c : Cell}

local notation "path_" => Active D h x y F slots l r l₀ xs R U sd d
local notation "pool_" => (leafPoints xs∪R∪U)
local notation "rd" => FingerTree.Code.read

open RootDelete (marked)
open Merger.Physical.BridgeCode (Script Atom)
variable {V : Point → Prop}

theorem Signals.mark (old : Signals D x.heap F live V) (ix : Index D x y slots F) (hp : p∈F) :
    Signals D (marked x.heap (D.base p)) F (markBit live p) (fun q => q≠p ∧ V q) := by
  have used := ((ix _ hp).free _ List.mem_cons_self).1
  have avail : D.base p∈(setField x.heap (D.base p) 3 (.ptr (D.base p))).keys := by
    rw [set_keys];exact used
  intro q hq
  by_cases eq : q=p
  · subst q
    simp [marked,set_read avail,set_read used,markBit,flag]
  have ne : D.base q≠D.base p := fun e => eq (ix.base_eq hq hp e)
  simpa [marked,set_read avail,set_read used,markBit,ne,eq] using old q hq

/-- The last copy leaves a null result for a hidden deletion, and the
original base pointer for a visible deletion. -/
def markRoot : Script 12 9 := BridgeCode.ops
  [.read 0 4 3,.write 0 3 0,.assignment (.clear 4),.write 0 4 4,.assignment (.copy 3 0)]

def visibility : Comparison 12 := .equal 0 4

theorem markRoot_runs (old : Signals D x.heap F live V) (hp : p∈F)
    (eq : src.heap=x.heap) (arg : src.reg 0=.ptr (D.base p)) :
    ∃t,(markRoot.code 0).Runs src t markRoot.cost src.size ∧
      t.heap=marked x.heap (D.base p) ∧ t.reg 0=flag (D.base p) (decide (V p)) ∧
      visibility.target t=some (decide (¬V p)) ∧ t.size=src.size := by
  let seen := flag (D.base p) (decide (V p))
  have bit := (old _ hp).2
  rw [←eq] at bit
  obtain ⟨row,lk,word⟩ := fetch bit
  let w : Entry := ⟨(((src.put 3 seen).put 4 .nil).put 0 seen).reg,marked src.heap (D.base p)⟩
  have start : markRoot.exec src=some w := by
    simp [markRoot,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,arg,lk,word,w,seen,marked,setField,Store.put,Function.update]
  refine ⟨w,(markRoot.sound 0 start).1,by change marked src.heap _=_;rw [eq],
    by simp [w,Store.put,seen],?_,by simp [w,Store.size,marked,set_keys]⟩
  by_cases h : V p <;> simp [visibility,Comparison.target,w,Store.put,Function.update,seen,flag,h]

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
