module

public import DCH.Hull.ChartSlotGrovePeerBase
import Mathlib.Tactic

/-! Identify the exact node cleared by the descent, then read its empty endpoints and count from the two mergers' return heap. -/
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

open Descent
theorem pick_leaf {J : Rows 9} {last : ℕ} (e : Destination hs ranks d p K)
    (links : Backlinks K J 2)
    (inst : Installed J (d.base p) e.scene.root e.scene.x.addr 2 leaf last) :
    leaf=e.scene.nodeOf := by
  have eq₁ := (links.same _ _ (by decide : (5 : Fin 9)≠4)).trans
    (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromTop)
  have eq₂ := (links.same _ _ (by decide : (5 : Fin 9)≠4)).trans
    (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromMiddle)
  have eq₃ := (links.same _ _ (by decide : (2 : Fin 9)≠4)).trans
    (Merger.Physical.SourceSplice.Extends.read (e.scene.pair.extends_.trans e.more) e.terminal.origin.1.level)
  cases inst with
  | more _ _ one _ _ tail =>
    obtain rfl := Word.ptr.inj (Option.some.inj (one.symm.trans eq₁))
    cases tail with
    | more _ _ two _ _ path =>
      obtain rfl := Word.ptr.inj (Option.some.inj (two.symm.trans eq₂))
      cases path with
      | stop term => exact Word.ptr.inj (Option.some.inj (term.origin.1.level.symm.trans eq₃))

theorem leaf_words (run : Replaced hs ranks d p H node x n src dst L e S) :
    let h := slice L e.scene.prior L
    Wire.word h e.scene.nodeOf 1=some .nil ∧ Wire.word h e.scene.nodeOf 8=some .nil ∧
      Wire.word h e.scene.nodeOf 2=some (.scalar 0) := by
  have live := read_live e.scene.selected_tree.current.count
  have sub := (prior_sound run).keys live
  obtain ⟨a,done_⟩ := run.run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,res,_,snd,_⟩ := done_.result.path.records
  obtain ⟨_,sent⟩ := res.issued.old
  obtain ⟨J,bottom,last,u,links,inst,pop,_⟩ := sent.result
  have chosen := pick_leaf e links inst
  subst bottom
  have initial := extends_mem (e.scene.pair.extends_.trans e.more) live
  have outside : e.scene.nodeOf∉(expand e.scene.pair e.more).issued.ownedRows :=
    fun m => e.scene.pair.fresh_ _ m live
  have read_ := snd.external e.scene.other_side _ initial outside
  have tip := inst.bottom
  dsimp only
  have same (f) : Wire.word (slice L e.scene.prior L) e.scene.nodeOf f=Wire.word L e.scene.nodeOf f := by
    simp only [Wire.word,FingerTree.Code.read,slice_inside sub]
  rw [same,same,same]
  simp only [Wire.word,read_,pop.updated,unlink_read tip.origin.1 (Descent.Vertical.bottom tip)]
  simp

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
