module

public import DCH.Hull.ChartSlotGrovePeerPreserved
import Mathlib.Tactic

/-! An untouched tip keeps its exact thread. An empty tip is protected by its zero count even when there is no first vertex. -/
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

theorem ActiveRow.not_empty (tag : ActiveRow H node pt)
    (cnt : Wire.word H node 2=some (.scalar 0)) : False := by
  rcases tag with ⟨_,ne⟩|⟨_,⟨nil_,_⟩|⟨_,ptr,_⟩⟩
  · exact ne cnt
  · cases Option.some.inj (nil_.symm.trans cnt)
  · cases Option.some.inj (ptr.symm.trans cnt)

theorem tip_thread (at_ : At d H T node X) (old : Extends H K)
    (out : Sound K L S) (sep : Disjoint T S) :
    Thread (slice K H L) node X ∧ Wire.word (slice K H L) node 2=some (.scalar X.length) := by
  have clean := out.clear_at old sep
  have slot (f : Fin 9) (ne : f≠6) : Wire.word (slice K H L) node f=Wire.word H node f := by
    rcases X with _|⟨x,xs⟩
    · have cnt : Wire.word K node 2=some (.scalar 0) := by
        simpa using Merger.Physical.SourceSplice.Extends.read old at_.count
      exact protected_row old (read_live at_.count) out (fun _ _ tag => tag.not_empty cnt) _ (.inl ne)
    exact clean.header at_.hull at_.thread at_.count List.mem_cons_self _ ne
  have cell : Reads H (slice K H L) (X.map Merger.Physical.Cell.addr) := by
    intro i hi f
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,path⟩ := at_.vertical x hx
    have hit := path.origin.1.level
    have ptr := (Merger.Physical.SourceSplice.Chain.hasPayload at_.thread.cells hx).1
    have miss : ∀q∈S,¬ActiveRow K x.addr q := by
      intro q hq tag
      rw [tag.cell old at_.thread.cells hx hit] at hq
      exact Finset.disjoint_left.mp sep (in_hull at_.hull hx) hq
    exact protected_row old (read_live ptr) out miss _ (.inr (address_of_ptr ptr))
  refine ⟨⟨at_.thread.forward.copy ?_,at_.thread.backward.copy ?_,at_.thread.unique,
    copied_chain at_.thread.cells cell ?_⟩,(slot 2 (by decide)).trans at_.count⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · exact slot _ (by decide)
    exact cell i mem _
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · exact slot _ (by decide)
    exact cell i (List.mem_reverse.mp mem) _
  · intro x hx
    have base := (Merger.Physical.SourceSplice.Chain.hasPayload at_.thread.cells hx).2
    exact coordinate_frame base (clean.point x base)

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
