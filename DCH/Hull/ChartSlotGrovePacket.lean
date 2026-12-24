module

public import DCH.Hull.ChartSlotGroveSolo
public import DCH.Hull.ChartSlotSoloTopLabel
public import DCH.Merger.Machine.BridgeLocality
public import DCH.JoinDelete.ReplyPath
import Mathlib.Tactic

/-! A child splice supplies a legal packet for the lower merger. Its reply is the entire packet for the extractor. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}



open JoinDelete (inputsAt newlyVisible Removal)
open Merger.Physical.BridgeCode (exclusive)

abbrev packet := JoinDelete.ReplyPath.reply

theorem packet_source {q : Point} (hit : q∈packet S p) :
    q∈S ∧ q≠p ∧ q∉UpperChain S :=
  JoinDelete.ReplyPath.source hit

theorem exclusive_inputs (apart : Disjoint S T) : exclusive (inputsAt false S T) := by
  have sub (S : Finset Point) : (UpperChain S).toFinset⊆S := fun _ h =>
    upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp h))
  exact apart.mono (sub S) (sub T)

open JoinDelete.ReplyPath (deletion)

namespace Layer
variable (v : Layer hs ranks d p H)

def before := inputsAt false v.leftBlock.lines v.rightBlock.lines
def after := inputsAt false (v.leftBlock.lines.erase p) (v.rightBlock.lines.erase p)

theorem hit : p∈UpperChain v.lines := by
  unfold lines
  rw [←v.pair.fork.upperHull.points]
  exact List.mem_map.mpr ⟨_,v.top,v.px⟩

theorem sides : v.chosen.lines∪v.other.lines=v.lines := by
  unfold lines chosen other
  cases v.side <;> simp [Finset.union_comm]

theorem ordered : inputsAt v.side v.chosen.lines v.other.lines=v.before := by
  unfold before chosen other
  cases v.side <;> rfl

theorem replaced : inputsAt v.side (v.chosen.lines.erase p) v.other.lines=v.after := by
  have out := v.outside
  unfold after chosen other at *
  cases h : v.side <;> rw [h] at out
  · change p∉v.rightBlock.lines at out
    rw [Finset.erase_eq_of_notMem out];rfl
  · change p∉v.leftBlock.lines at out
    rw [Finset.erase_eq_of_notMem out];rfl

theorem lower :
    Merger.LegalReplace v.before v.side p (packet v.chosen.lines p) ∧
    v.before.replace v.side p (packet v.chosen.lines p)=v.after ∧
    p∉v.before.side (!v.side) ∧ exclusive v.after ∧
    v.before.report v.after=packet v.lines p := by
  have call := (deletion v.chosen.lines p).legal_call v.side
    (v.sides.symm ▸ v.hit : p∈UpperChain (v.chosen.lines∪v.other.lines)) v.selected_point
  dsimp only at call
  rw [v.ordered,v.replaced] at call
  refine ⟨call.1,call.2,?_,exclusive_inputs
    (v.apart.mono (Finset.erase_subset ..) (Finset.erase_subset ..)),?_⟩
  · have neq : p∉UpperChain v.other.lines := fun h =>
      v.outside (upperVertices_subset _ (mem_upperChain.mp h))
    rw [←v.ordered]
    cases v.side <;> exact neq
  · simp only [before,after,Merger.Inputs.report,JoinDelete.inputsAt_visible,
      packet,JoinDelete.ReplyPath.reply,lines,newlyVisible,Finset.erase_union_distrib]
    congr 1

theorem fresh {q : Point} (old : q∈packet v.chosen.lines p) :
    q∈v.chosen.lines ∧ q≠p ∧ q∉v.other.lines ∧ q∉v.before.points := by
  obtain ⟨mem,ne,hidden⟩ := packet_source old
  have dis : Disjoint v.chosen.lines v.other.lines := by
    unfold chosen other
    cases v.side
    · exact v.apart
    · exact v.apart.symm
  have away := Finset.disjoint_left.mp dis mem
  have absent : q∉UpperChain v.other.lines := fun h =>
    away (upperVertices_subset _ (mem_upperChain.mp h))
  refine ⟨mem,ne,away,?_⟩
  rw [←v.ordered]
  cases v.side <;> simp only [Merger.Inputs.points,inputsAt,Bool.false_eq_true,ite_false,ite_true,
    Finset.mem_union,List.mem_toFinset,absent,hidden,or_self,not_false_eq_true]

end Layer

open SingletonEdit.Upper (side visible)

theorem extractor (hit : p∈UpperChain S) :
    Merger.LegalReplace (side S) false p (packet S p) ∧
    (side S).replace false p (packet S p)=side (S.erase p) ∧
    p∉(side S).side (!false) ∧ exclusive (side (S.erase p)) ∧
    (side S).report (side (S.erase p))=packet S p := by
  have call := (deletion S p).legal_call false (R:=∅)
    (by simpa using hit) (upperVertices_subset _ (mem_upperChain.mp hit))
  refine ⟨call.1,call.2,?_,exclusive_inputs (Finset.disjoint_empty_right _),?_⟩
  · change p∉UpperChain ∅
    rw [SingletonEdit.Upper.empty]
    exact List.not_mem_nil
  rw [Merger.Inputs.report,visible,visible]
  rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
