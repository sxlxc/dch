module

public import DCH.Hull.ChartSlotGroveIndexEffect
import Mathlib.Tactic

/-! Transport all old private anchors except the deleted one, and insert the fresh anchors. -/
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
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index (Anchors)
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire (pair)
variable {P Q Y : List Cell} {end_ : Word}

namespace ArenaEdit

/-- Old anchors continue to refer to the actual surviving children. The removed
occurrence need not be in the child's current list. -/
def Survivors (h : Storage) (A B P Q : List Cell) (p : Point) :=
  ∀e,∀x∈pair A B e,x.point≠p →
    ∃y∈pair P Q e,y.point=x.point ∧ FingerTree.Code.read h x.addr 7=some (.ptr y.addr)

structure Positions (s : Local) (A B P Q : List Cell) (p : Point) (d : Bool)
    (L : List Point) : Prop where
  stable : Survivors s.heap A B P Q p
  inserted : ∃(Y : List Cell),∃end_,Y.map Cell.point=L ∧ Y⊆pair P Q d ∧
    s.reg 8=nextAt (Y.map Cell.addr) end_ ∧ Links s.heap 1 (Y.map Cell.addr) end_

theorem after_splice {t u : Local} {cost peak}
    (run : (edit d).Runs t u cost peak)
    (survivors : Survivors h A B P Q p) (ext : Extends h t.heap)
    (fresh : Index.Write.Aligned t.heap xs Y) (within : Y⊆pair P Q d)
    (split : cells d A B=pre++old::post)
    (gone : p∉(I.replace d p L).points)
    (left : (RemovalModel.chain d A B pre xs post false).map Cell.point=(I.replace d p L).left)
    (right : (RemovalModel.chain d A B pre xs post true).map Cell.point=(I.replace d p L).right) :
    Anchors u.heap (RemovalModel.chain d A B pre xs post false)
      (RemovalModel.chain d A B pre xs post true) P Q := by
  intro e x hx
  have points : x.point∈(I.replace d p L).points := by
    cases e with
    | false => exact Finset.mem_union_left _ (List.mem_toFinset.mpr (left ▸ List.mem_map_of_mem hx))
    | true => exact Finset.mem_union_right _ (List.mem_toFinset.mpr (right ▸ List.mem_map_of_mem hx))
  have here : x∈RemovalModel.chain d A B pre xs post e := by cases e <;> exact hx
  have ne : x.point≠p := fun eq => gone (eq ▸ points)
  have prior (orig : x∈cells e A B) : ∃y∈pair P Q e,y.point=x.point ∧
      FingerTree.Code.read u.heap x.addr 7=some (.ptr y.addr) := by
    obtain ⟨y,hy,pt,anchor⟩ := survivors e x orig ne
    exact ⟨_,hy,pt,Index.Write.through_edit run (Extends.read ext anchor)⟩
  rw [RemovalModel.chain] at here
  split at here
  · rename_i eq
    subst e
    by_cases new_ : x∈xs
    · obtain ⟨y,hy,pt,anchor⟩ := fresh x new_
      exact ⟨_,within hy,pt,Index.Write.through_edit run anchor⟩
    apply prior
    rw [split]
    simp only [List.mem_append,List.mem_cons] at here ⊢
    tauto
  exact prior here

end ArenaEdit

end DCH.JoinDelete.Physical.ForkPath.Borrowed
