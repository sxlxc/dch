module

public import DCH.Hull.ChartSlotGroveLiftRound
import Mathlib.Tactic

/-! For a cold block, charge each activated parent once to the original insertion budget. The estimates apply to every possible shape of the return path. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

namespace Upward
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

theorem bounded {j : ℕ} (depth : xs.length≤j)
    (sub : ∀U∈xs,p∈UpperChain U ∧ U⊆S) :
    prepaid S xs≤58744*(S.card*(j+1)) ∧ reports p xs≤S.card*j := by
  have aux (ys : List (Finset Point)) (inside : ∀U∈ys,p∈UpperChain U ∧ U⊆S) :
      balance ys≤8*(S.card*ys.length) ∧ activation ys≤S.card*ys.length ∧
        reports p ys≤S.card*ys.length := by
    induction ys with
    | nil => simp [balance,activation,reports]
    | cons U ys ih =>
      obtain ⟨hit,subset⟩ := inside U List.mem_cons_self
      have size := Finset.card_le_card subset
      have prior := ih fun _ h => inside _ (.tail _ h)
      have credit_ := JoinDelete.ReplyPath.upper U
      have chain : (UpperChain U).length≤U.card := by
        rw [JoinDelete.chain_length]
        exact Finset.card_le_card fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)
      have count : (packet U p).length+1≤U.card := JoinDelete.ReplyPath.reply_size hit
      rw [List.length_cons,Nat.mul_succ]
      change credit U+balance ys≤_ ∧ (UpperChain U).length+activation ys≤_ ∧
        (packet U p).length+reports p ys≤_
      omega
  obtain ⟨a,b,c⟩ := aux xs sub
  have scale := Nat.mul_le_mul_left S.card depth
  refine ⟨?_,c.trans scale⟩
  unfold prepaid
  rw [Nat.mul_succ]
  omega

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
