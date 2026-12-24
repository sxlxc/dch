module

public import DCH.Merger.Machine.ScanPivotNativeHandoffGate
import Mathlib.Tactic

/-! Reserve two scratch registers for a retiring guard and its surviving predecessor. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Handoff
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

abbrev Extra := Fin 2 → Word

def wide (s : Local) (loc : Point→ℕ) (wallet : Wallet) (e : Extra) : Store 16 9 :=
  (Relay.enter s loc wallet).extend e

def saved (loc : Point→ℕ) (u y : Point) : Extra := ![.ptr (loc u),.ptr (loc y)]

theorem same16 {s t : Store 16 9} (h : ∀i,s.reg i=t.reg i) (e : s.heap=t.heap) : s=t := by
  cases s
  cases t
  exact congrArg₂ Store.mk (funext h) e

def preserve : Script 16 9 := ops [.assignment (.copy 5 14),.assignment (.copy 4 15)]

theorem preserve_exec (e : Extra) (wallet : Wallet) (low : s.reg 5=.ptr (loc u))
    (high : s.reg 4=.ptr (loc y)) :
    preserve.exec (wide s loc wallet e)=some (wide s loc wallet (saved loc u y)) := by
  simp only [preserve,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,Option.some.injEq]
  refine same16 ?_ rfl
  intro i
  fin_cases i <;> first |rfl|exact high|exact low

def setup : Script 16 9 := ops [.assignment (.copy 0 9),.assignment (.clear 0),
  .assignment (.copy 15 1),.assignment (.copy 14 4),.assignment (.copy 14 5)]

def staged (s : Local) (loc : Point→ℕ) (u y : Point) : Local :=
  ((((s.put 9 (s.reg 0)).put 0 .nil).put 1 (.ptr (loc y))).put 4 (.ptr (loc u))).put 5 (.ptr (loc u))

theorem setup_exec (s : Local) (loc : Point→ℕ) (u y : Point) :
    setup.exec (wide s loc empty (saved loc u y))=
      some (wide (staged s loc u y) loc empty (saved loc u y)) := by
  simp only [setup,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,Option.some.injEq]
  refine same16 ?_ rfl
  intro i
  fin_cases i <;> rfl

def finish (d : Bool) : Script 16 9 := ops [
  .assignment (.copy 1 (if d then 10 else 12)),.assignment (.copy 4 (if d then 11 else 13)),
  .assignment (.copy 9 0)]

theorem finish_exec (e : Extra) (d : Bool) (arg : Zig.Args s loc [u] R y)
    (last : ∃x,R.getLast?=some x) :
    (finish d).exec (wide s loc empty e)=
      some (wide (s.put 0 (s.reg 9)) loc (renew empty (!d) y (target R y)) e) := by
  obtain ⟨x,last⟩ := last
  have id : target R y=x := by simp [target,last]
  have high := arg.cur
  have low : s.reg 4=.ptr (loc x) := by rw [arg.cand,last];rfl
  simp only [finish,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,Option.some.injEq,id]
  refine same16 ?_ rfl
  intro i
  cases d <;> fin_cases i <;> first |rfl|exact high|exact low

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
