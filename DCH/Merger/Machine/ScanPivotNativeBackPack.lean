module

public import DCH.Merger.Machine.ScanPivotNativeBackBegin
import Mathlib.Tactic

/-! Borrow the active bank slots for the caller's pivot and packet while walking the predecessor links. The inactive bank is left alone. -/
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

namespace Zig.Back
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def reserve (s : Local) (loc : Point→ℕ) (wallet : Wallet) (d : Bool) : Fin 4 → Word :=
  if d then ![book loc wallet 0,book loc wallet 1,s.reg 0,s.reg 1]
  else ![s.reg 0,s.reg 1,book loc wallet 2,book loc wallet 3]

def getTip (d : Bool) : Wide :=
  .branch (.equal (key d) (value d)) (assign (.clear 7)) (assign (.copy (value d) 7))

def pack (d : Bool) : Wide := .seq (getTip d) (ops [
  .assignment (.copy 0 (key d)),.assignment (.copy 1 (value d)),
  .assignment (.copy 4 1),.assignment (.copy 7 4),
  .assignment (.clear 0),.assignment (.clear 2),.assignment (.clear 5)])

def staged (s : Local) (a : Word) : Local :=
  (((((s.put 7 a).put 1 (s.reg 4)).put 4 a).put 0 .nil).put 2 .nil).put 5 .nil

theorem get_exec (d : Bool) (s : Local) (tab : Table h I loc f)
    (vu : u∈I.visible) (hit : wallet d=some (u,target P u)) (head_ : Head I (!d) u P) :
    (getTip d).exec (Relay.enter s loc wallet)=
      some ((Relay.enter s loc wallet).put 7 (Publish.encode loc P.getLast?)) := by
  have a : (Relay.enter s loc wallet).reg (key d)=.ptr (loc u) := by rw [by_key,hit];rfl
  have b : (Relay.enter s loc wallet).reg (value d)=.ptr (loc (target P u)) := by
    have eq : (Relay.enter s loc wallet).reg (value d)=Publish.encode loc ((wallet d).map Prod.snd) := by
      cases d <;> rfl
    rw [eq,hit];rfl
  have cap := head_.cap
  cases eq : P.getLast? with
  | none =>
    have test : (Comparison.equal (key d) (value d)).target (Relay.enter s loc wallet)=some true := by
      simp [Comparison.target,a,b,target,eq]
    rw [getTip,Script.exec,test];rfl
  | some x =>
    rw [eq] at cap
    have hx := Tangent.side_subset _ _ (List.mem_toFinset.mpr (head_.members (List.mem_of_getLast? eq)))
    have ne : loc u≠loc x := fun id => cap.1.ne' (congrArg Prod.fst
      (tab.keys (upperVertices_subset _ (mem_upperChain.mp vu)) hx id))
    have test : (Comparison.equal (key d) (value d)).target (Relay.enter s loc wallet)=some false := by
      simp [Comparison.target,a,b,target,eq,ne]
    simp [getTip,Script.exec,test,assign,Atom.exec,Assignment.eval,b,target,eq,Publish.encode]

theorem pack_exec (d : Bool) (s : Local) (tab : Table h I loc f)
    (vu : u∈I.visible) (hit : wallet d=some (u,target P u)) (head_ : Head I (!d) u P) :
    (pack d).exec (Relay.enter s loc wallet)=
      some ((staged s (Publish.encode loc P.getLast?)).extend (reserve s loc wallet d)) := by
  simp only [pack,Script.exec,get_exec d s tab vu hit head_,Option.bind_some,ops,Atom.exec,
    Assignment.eval,Option.some.injEq]
  refine same_store ?_ rfl
  intro i
  cases d <;> fin_cases i <;> rfl

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
