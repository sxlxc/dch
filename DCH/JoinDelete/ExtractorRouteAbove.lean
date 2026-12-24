module

public import DCH.JoinDelete.ExtractorRouteJoin
import Mathlib.Tactic

/-! Construct the pair on one heap from three threaded input hulls. The first root is an actual machine result and the third input needs one saved word. -/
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

variable {S R U : Finset Point} {m n : Mem} {node N : ℕ} {cells : List Cell}
  {ans : CallResult Cache}
open Merger.Physical.BridgeCode (exclusive)

variable {m' n' : Mem} {node' l' r' N' : ℕ} {cells' : List Cell} {ans' : CallResult Cache}
local notation "child_" => Born D m n node l r S R N cells x ans
local notation "parent_" => Born D m' n' node' l' r' (S∪R) U N' cells' y ans'

open Merger.Physical.BridgeCode (Script assign)
variable {thirdRoot : ℕ} {third : List Cell}

/-- Give the freshly threaded fork to the upper merger. The opposite
root stays in register sixteen during the first birth. -/
def position : Script (16+1) 9 :=
  .seq (assign (.copy 13 12)) (assign (.copy 16 15))

def staged (n : Mem) (r : ℕ) : Store (16+1) 9 :=
  ((n.extend (fun _ : Fin 1 => .ptr r)).put 12 (n.reg 13)).put 15 (.ptr r)

def loaded (n : Mem) (r : ℕ) : Mem :=
  Store.base (K:=1) (staged n r)

theorem position_runs (n : Mem) (r : ℕ) :
    (position.code 0).Runs (n.extend (fun _ : Fin 1 => .ptr r)) (staged n r) 3 n.size ∧
    (loaded n r).heap=n.heap ∧ (loaded n r).reg 12=n.reg 13 ∧
    (loaded n r).reg 15=.ptr r := by
  have r13 : (n.extend (fun _ : Fin 1 => .ptr r)).reg 13=n.reg 13 := rfl
  have r16 : (n.extend (fun _ : Fin 1 => .ptr r)).reg 16=.ptr r := rfl
  have go : position.exec (n.extend (fun _ : Fin 1 => .ptr r))=some (staged n r) := by
    simp [position,assign,Script.exec,Merger.Physical.BridgeCode.Atom.exec,Assignment.eval,
      staged,Store.put,Function.update,r13,r16]
  exact ⟨(position.sound 0 go).1,rfl,rfl,rfl⟩

theorem Born.above (child : child_)
    (rhs : Thread m.heap thirdRoot third) (last : JoinVisibility.HullList D m.heap U third)
    (sep : Disjoint (S∪R) U) :
    ∃n' node' cells' y ans',
      Born D (loaded n thirdRoot) n' node' node thirdRoot
        (S∪R) U (cells.length+third.length) cells' y ans' ∧
      Pair D (x.movedTo n'.heap) y := by
  have ext : Extends m.heap (loaded n thirdRoot).heap := child.before
  have third_ : JoinVisibility.HullList D (loaded n thirdRoot).heap U third :=
    ⟨ext.chain last.chain,last.points,last.handles⟩
  obtain ⟨n',node',cells',y,ans',other⟩ := birth (loaded n thirdRoot) child.root.level
    (rhs.extend ext) child.hull third_ child.top rfl sep
  exact ⟨n',node',cells',y,ans',other,child.pair other child.heap
    (fun _ hit => input_base last hit)⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
