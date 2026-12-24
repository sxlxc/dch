module

public import DCH.Hull.ChartSlotGrovePeerCarry
public import DCH.Hull.ChartSlotGrovePeerTerminal
import Mathlib.Tactic

/-! Recover the entire unedited child on the same restricted heap as the edited child. -/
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


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}


variable {Y E F : List Merger.Physical.Cell} {pt : Point}

open Merger.Physical.SharedHandle.Retained (read_live)

open Merger.Physical (Base)
open JoinDelete.Physical.JoinVisibility (HullList)
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SourceSplice (Extends.read)

open Merger.Physical.SharedHandle.Alignment (Item)
variable {I : Merger.Inputs} {dir : ℕ}

open Operand.Index

theorem Sound.tree (out : Sound K L S) (tree : Family hs ranks pool d H l node X)
    (old : Extends H K) (sep : Disjoint l.lines S) :
    Family hs ranks pool d (slice K H L) l node X := by
  induction tree with
  | @tip h b node X live mem space =>
    have clear := out.clear_at old sep
    obtain ⟨th,count⟩ := tip_thread live old out sep
    have sub : h.keys⊆(slice K h L).keys := fun _ hi =>
      slice_keys.mpr ⟨out.keys (extends_mem old hi),.inl (fun _ => hi)⟩
    refine .tip ⟨th,⟨th.cells,live.hull.points,live.hull.handles⟩,count,?_⟩
      ⟨mem.unit,mem.small,?_,mem.away,mem.detached,mem.controller.trans sub,mem.reserve⟩ (space.trans sub)
    · intro x hx
      rw [live.hull.handles x hx]
      exact tip_clear live mem.bottom clear x hx
    exact fun x hx => (clear.cell live.hull hx 5 (by decide)).trans (mem.bottom x hx)
  | branch points size balanced fork left right apart live idx ih₁ ih₂ =>
    rw [points] at sep
    let mount := peer fork old idx sep out
    have first := ih₁ (fork.extends_.trans old) (Disjoint.mono_left Finset.subset_union_left sep)
    have second := ih₂ (fork.extends_.trans old) (Disjoint.mono_left Finset.subset_union_right sep)
    refine .branch points size balanced mount first second apart
      ⟨mount.parent.level,mount.currentImage.upperHull,
        Option.map_eq_some_iff.mpr ⟨_,mount.parent.data,rfl⟩,?_⟩ idx
    intro x hx
    rw [mount.currentImage.upperHull.handles x hx]
    have clear := out.clear_at old sep
    exact fork_clear fork clear (family_clear left
      (clear.restrict fork.extends_ Finset.subset_union_left))
      (family_clear right (clear.restrict fork.extends_ Finset.subset_union_right)) x hx

theorem Sound.sibling (v : Layer hs ranks d p H) (out : Sound K J v.chosen.lines)
    (orig : Extends H K) : OtherTree v (slice K v.prior J) := by
  have ex := v.pair.extends_.trans orig
  unfold OtherTree Layer.other
  unfold Layer.chosen at out
  cases h : v.side <;> simp only [h,pair,Bool.false_eq_true,ite_false,ite_true,
    Bool.not_false,Bool.not_true] at out ⊢
  · exact out.tree v.rhs ex v.apart.symm
  exact out.tree v.lhs ex v.apart

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
