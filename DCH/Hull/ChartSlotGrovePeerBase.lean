module

public import DCH.Hull.ChartSlotGrovePeerLocal
import Mathlib.Tactic

/-! The two bottom replacements preserve the unselected subtree in the child frame. -/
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

variable {e : Destination hs ranks d p K} {src dst : Descent.Machine}
open Merger.Physical.SourceSplice (setField)

theorem prior_sound (run : Replaced hs ranks d p H node x n src dst L e S) :
    Sound e.scene.prior (slice L e.scene.prior L) e.scene.chosen.lines := by
  have ex := e.scene.pair.extends_.trans run.trace.enclosed
  have subset : e.scene.prior.keys⊆(slice L e.scene.prior L).keys :=
    fun _ hi => slice_keys.mpr ⟨run.keys (extends_mem ex hi),.inl (fun _ => hi)⟩
  have live := e.scene.selected_tree.current
  have chosen := e.scene.selected
  refine ⟨⟨subset,?_,?_⟩,?_⟩
  · rintro c ⟨row,rd,a,b⟩
    exact slice_coords _ _ ((Sound.initial run).point c ⟨_,ex _ _ rd,a,b⟩)
  · intro q hq i tag f ne
    refine prior_row run tag.live ?_ ?_ f (.inl ne)
    · rintro rfl
      have eq := tag.occ (Extends.refl _) chosen live.thread.cells e.terminal.origin.1.level
      exact hq (eq.symm ▸ in_hull live.hull chosen)
    · rintro rfl
      have top := Descent.Vertical.bottom e.terminal
      rcases tag with ⟨_,ptr,_⟩|⟨_,j,ptr,cell⟩
      · cases Option.some.inj (ptr.symm.trans top.empty)
      rw [Word.ptr.inj (Option.some.inj (ptr.symm.trans top.first))] at cell
      rw [cell.unique (chain_payload live.thread.cells chosen)] at hq
      exact hq (in_hull live.hull chosen)
  · intro i hi miss
    refine prior_row run hi ?_ ?_
    · rintro rfl
      exact miss _ (in_hull live.hull chosen)
        (cell_active (Extends.refl _) live.thread.cells chosen e.terminal.origin.1.level)
    rintro rfl
    obtain ⟨q,hq,tag⟩ := header_active (Extends.refl _) live.thread live.count live.hull chosen
    exact miss q hq tag

theorem prior_other (v : Layer hs ranks d p H)
    (prior : Sound v.prior L v.chosen.lines) : OtherTree v L := by
  unfold OtherTree Layer.other
  unfold Layer.chosen at prior
  cases h : v.side <;> simp only [h,pair,Bool.false_eq_true,ite_false,ite_true,
    Bool.not_false,Bool.not_true] at prior ⊢
  · simpa only [slice_all] using prior.tree v.rhs (Extends.refl _) v.apart.symm
  simpa only [slice_all] using prior.tree v.lhs (Extends.refl _) v.apart

theorem terminal_sibling (res : Replaced hs ranks d p H node x n src dst L e S) :
    OtherTree e.scene (slice L e.scene.prior L) :=
  prior_other e.scene (prior_sound res)

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
