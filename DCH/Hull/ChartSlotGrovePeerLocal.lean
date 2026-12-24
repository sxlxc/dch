module

public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Before the lowest two replacements no header of either merger is part of the child frame. Only the selected occurrence and its leaf can be written inside it. -/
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

theorem safe_prior (e : Destination hs ranks d p K) (hi : i∈e.scene.prior.keys)
    (nz : i≠e.scene.z.addr) (nn : i≠e.scene.nodeOf) :
    Descent.Protected K [i] e.scene.x.addr 2 := by
  have mid : i≠e.scene.y.addr := by
    rintro rfl
    exact e.scene.pair.fresh_ _ (e.scene.pair.lower (List.mem_map_of_mem e.scene.middle)) hi
  exact .next (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromTop)
    (fun m => mid (List.mem_singleton.mp m).symm)
    (.next (Merger.Physical.SourceSplice.Extends.read e.more e.scene.fromMiddle)
      (fun m => nz (List.mem_singleton.mp m).symm)
      (.done (Merger.Physical.SourceSplice.Extends.read (e.scene.pair.extends_.trans e.more)
        e.terminal.origin.1.level) (fun m => nn (List.mem_singleton.mp m).symm)))

theorem prior_row (run : Replaced hs ranks d p H node x n src dst L e S)
    (hi : i∈e.scene.prior.keys) (nz : i≠e.scene.z.addr) (nn : i≠e.scene.nodeOf)
    (f : Fin 9) (guard : f≠6 ∨ Operand.Index.Address e.scene.prior i) :
    Wire.word (slice L e.scene.prior L) i f=Wire.word e.scene.prior i f := by
  have ex := e.scene.pair.extends_.trans e.more
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
  have eq := (ex _ _ rd).trans rd.symm
  have live := run.keys (extends_mem (e.scene.pair.extends_.trans run.trace.enclosed) hi)
  have kept : i∈(slice L e.scene.prior L).keys := slice_keys.mpr ⟨live,.inl fun _ => hi⟩
  obtain ⟨a,done_⟩ := run.run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,res,_,snd,_⟩ := done_.result.path.records
  obtain ⟨_,sent⟩ := res.issued.old
  have use : f≠6 ∨ Operand.Index.Address K i := by
    simp only [Operand.Index.Address,Wire.word,FingerTree.Code.read,eq]
    exact guard
  rw [Wire.word,FingerTree.Code.read,slice_inside kept]
  have outside : i∉(expand e.scene.pair e.more).issued.ownedRows :=
    fun m => e.scene.pair.fresh_ _ m hi
  exact (snd.external e.scene.other_side i (extends_mem ex hi) outside f).trans
    ((sent_safe sent (safe_prior e hi nz nn) f use).trans
      (congrArg (Option.map (fun u : Fin 9 → Word => u f)) eq))

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
