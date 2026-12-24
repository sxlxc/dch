module

public import DCH.JoinDelete.ExtractorRouteBatch
import Mathlib.Tactic

/-! Save the lower packet across the upper call and recover both nodes by following the old slots. -/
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

open Merger.Physical.BridgeCode (Script Atom)
variable {j : ℕ} {src dst : Entry} {lo hi : Word}
def held (j : ℕ) (lo : Word) : Fin 2 → Word := fun a => if a=0 then .ptr j else lo

/-- After passing the packet, save its head in the remaining register. -/
def saveHead : Script (10+2) 9 := BridgeCode.assign (.copy 1 11)

theorem saveHead_runs (t : Local) (i j : ℕ) :
    (saveHead.code 0).Runs ((resume t j).extend (fun _ : Fin 1 => .ptr i))
      ((nextEntry t j).extend (held j (t.reg 0))) 1 t.size := by
  let a := (resume t j).extend (fun _ : Fin 1 => .ptr i)
  let b := a.put 11 (a.reg 1)
  have go : saveHead.exec a=some b := rfl
  have low : Store.base (R:=10) (K:=2) b=nextEntry t j := by
    apply congrArg (fun reg => Store.mk reg t.heap)
    funext z;fin_cases z <;> rfl
  have high : Store.extra (R:=10) (K:=2) b=held j (t.reg 0) := by
    funext z;fin_cases z <;> rfl
  rw [←low,←high,Store.extend_base]
  exact (saveHead.sound 0 go).1

def retrieve : Script (10+2) 9 := BridgeCode.ops [
  .read 10 5 9,.read 9 2 9,.read 10 2 10,
  .assignment (.copy 0 6),.assignment (.copy 11 0),.assignment (.clear 3)]

def switched (src : Entry) (l r : ℕ) (lo : Word) :=
  ((((src.put 9 (.ptr l)).put 10 (.ptr r)).put 6 (src.reg 0)).put 0 lo).put 3 .nil

theorem retrieve_runs (arg : src.reg 10=.ptr j) (lower : src.reg 11=lo)
    (down : FingerTree.Code.read src.heap j 5=some (.ptr i))
    (child : FingerTree.Code.read src.heap i 2=some (.ptr l))
    (top : FingerTree.Code.read src.heap j 2=some (.ptr r)) :
    (retrieve.code 0).Runs src (switched src l r lo) 12 src.size := by
  obtain ⟨a,at_,first⟩ := fetch down
  obtain ⟨b,bk,second⟩ := fetch child
  obtain ⟨c,ck,third⟩ := fetch top
  rw [at_] at ck
  obtain rfl := Option.some.inj ck
  have go : retrieve.exec src=some (switched src l r lo) := by
    simp [retrieve,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,Store.put,
      Function.update,arg,lower,at_,bk,first,second,third,switched]
  exact (retrieve.sound 0 go).1

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
