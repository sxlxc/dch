module

public import DCH.Merger.Machine.ScanPivotNativeRelayWallet
import Mathlib.Tactic

/-! A fixed register bank attached to each physical Replace call. Registers 10–13 hold public handle addresses, including the self sentinel. -/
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

namespace Zig.Relay
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

abbrev Wide := Script 14 9

def key (d : Bool) : Fin 14 := if d then 12 else 10
def value (d : Bool) : Fin 14 := if d then 13 else 11
def book (loc : Point→ℕ) (w : Wallet) : Fin 4 → Word :=
  ![Publish.encode loc ((w false).map Prod.fst),Publish.encode loc ((w false).map Prod.snd),
    Publish.encode loc ((w true).map Prod.fst),Publish.encode loc ((w true).map Prod.snd)]

def enter (s : Local) (loc : Point→ℕ) (w : Wallet) : Store 14 9 := s.extend (book loc w)

theorem by_key (s : Local) (loc : Point→ℕ) (w : Wallet) (d : Bool) :
    (enter s loc w).reg (key d)=Publish.encode loc ((w d).map Prod.fst) := by cases d <;> rfl

theorem agree (old : Valid I wallet) (eq : ∀q∈I.points,loc q=start q) :
    book loc wallet=book start wallet := by
  have first (d : Bool) : Publish.encode loc ((wallet d).map Prod.fst) =
      Publish.encode start ((wallet d).map Prod.fst) := by
    cases h : wallet d with
    | none => rfl
    | some pair =>
      obtain ⟨y,x⟩ := pair
      have id := eq y (upperVertices_subset _ (mem_upperChain.mp (old d y x h).1.2))
      exact congrArg Word.ptr id
  have second (d : Bool) : Publish.encode loc ((wallet d).map Prod.snd) =
      Publish.encode start ((wallet d).map Prod.snd) := by
    cases h : wallet d with
    | none => rfl
    | some pair =>
      obtain ⟨y,x⟩ := pair
      exact congrArg Word.ptr (eq x (old d y x h).2.2)
  unfold book
  rw [first,first,second,second]

def pick (d : Bool) : Wide := ops [.assignment (.copy 0 5),.assignment (.copy 1 6),
  .assignment (.clear 0),.assignment (.copy (key d) 1),.assignment (.copy (value d) 4)]
def hand (s : Local) (loc : Point→ℕ) (y x : Point) : Local :=
  ((((s.put 5 (s.reg 0)).put 6 (s.reg 1)).put 0 .nil).put 1 (.ptr (loc y))).put 4 (.ptr (loc x))

theorem same_store {s t : Store 14 9} (h : ∀i,s.reg i=t.reg i) (e : s.heap=t.heap) : s=t := by
  cases s
  cases t
  exact congrArg₂ Store.mk (funext h) e

theorem pick_exec (s : Local) (loc : Point→ℕ) (hit : wallet d=some (y,x)) :
    (pick d).exec (enter s loc wallet)=some (enter (hand s loc y x) loc wallet) := by
  cases d <;>
    simp only [pick,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,Option.some.injEq] <;>
    refine same_store ?_ rfl <;> intro i <;> fin_cases i <;>
    first |rfl|simp only [enter,Store.extend,book,hit];rfl

end Zig.Relay

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
