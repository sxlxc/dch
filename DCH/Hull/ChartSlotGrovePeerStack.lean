module

public import DCH.Hull.ChartSlotGrovePeerActive
import Mathlib.Tactic

/-! Every return-link write goes to an occurrence of the deleted point. -/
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
theorem move_tag (eq : pt=p) (tag : ActiveRow H i pt) : ActiveRow H i p := eq ▸ tag

theorem unchanged (path : Reached hs ranks d p K H node x n J w e S)
    (orig : Extends H D) (miss : ¬ActiveRow D i p) : K.lookup i=J.lookup i := by
  induction path with
  | halt => rfl
  | push v _ _ _ _ _ ih =>
    have top : i≠v.x.addr := by
      rintro rfl
      exact miss (move_tag v.px (cell_active orig v.pair.parent.level.cells v.top v.top_level.level))
    have mid : i≠v.y.addr := by
      rintro rfl
      exact miss (move_tag v.py (cell_active orig v.pair.lowerLevel.level.cells v.middle v.mid_level.level))
    have away {a} (ne : i≠a) (Z : Rows 9) (word : Word) :
        (setField Z a 4 word).lookup i=Z.lookup i := by
      unfold setField
      split
      · rfl
      · exact Finmap.lookup_insert_of_ne _ ne
    rw [ih (v.pair.extends_.trans orig),Layer.stack,away mid,away top]

theorem safe (e : Destination hs ranks d p K) (orig : Extends e.heap D)
    (miss : ¬ActiveRow D i p) :
    Descent.Protected K [i] e.scene.x.addr 2 := by
  have before := e.scene.pair.extends_.trans orig
  have ne : i≠e.scene.z.addr := by
    rintro rfl
    exact miss (move_tag e.scene.pz (cell_active before e.scene.selected_tree.current.thread.cells
      e.scene.selected e.terminal.origin.1.level))
  have mid : i≠e.scene.y.addr := by
    rintro rfl
    exact miss (move_tag e.scene.py (cell_active orig e.scene.pair.lowerLevel.level.cells
      e.scene.middle e.scene.mid_level.level))
  have last : i≠e.scene.nodeOf := by
    rintro rfl
    have term := Descent.Vertical.bottom e.terminal
    have one := Merger.Physical.SourceSplice.Extends.read before term.one
    have ptr := Merger.Physical.SourceSplice.Extends.read before term.first
    have cell := (chain_payload e.scene.selected_tree.current.thread.cells e.scene.selected).more before
    rw [e.scene.pz] at cell
    apply miss
    exact .inl ⟨.inr ⟨⟨1,by simpa using one⟩,_,ptr,cell⟩,by simp [Wire.word,one]⟩
  exact .next (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromTop)
    (fun m => mid (List.mem_singleton.mp m).symm)
    (.next (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromMiddle)
      (fun m => ne (List.mem_singleton.mp m).symm)
      (.done (Merger.Physical.SourceSplice.Extends.read (e.scene.pair.extends_.trans e.more)
        e.terminal.origin.1.level) (fun m => last (List.mem_singleton.mp m).symm)))


open Descent in
theorem sent_safe {t : Descent.Machine}
    (sent : Sent d p H K node i n t) (off : Protected H [j] i n)
    (f : Fin 9) (guard : f≠6 ∨ Operand.Index.Address H j) :
    Wire.word K j f=Wire.word H j f := by
  obtain ⟨J,leaf,last,u,changed,installed,out,_,written⟩ := sent.result
  have avoid := installed.untouched (off.change changed.same)
  have term := installed.bottom
  have diff : j≠leaf := fun e => avoid (e ▸ List.mem_cons_self)
  have ne : ¬(j=d.base p ∧ f=6) := by
    rintro ⟨rfl,rfl⟩
    obtain ⟨a,rd⟩ := term.origin.1.baseRow
    exact (guard.resolve_left (fun h => h rfl)) a ((changed.same _ _ (by decide)).symm.trans rd)
  rw [Wire.word,out.updated,unlink_read term.origin.1 (Vertical.bottom term)]
  simp [ne,diff,FingerTree.Code.read,written.fixed off j List.mem_cons_self]

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
