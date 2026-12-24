module

public import DCH.Hull.ChartSlotGrovePeerLookup
import Mathlib.Tactic

/-! All public and private addresses of a sibling are separate from writes charged to a disjoint point set. -/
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

theorem mounted_address (idx : Operand.Index.Indexed q) (hi : k∈q.issued.ownedRows) :
    Address J k := by
  simp only [Wire.Image.ownedRows,List.mem_append] at hi
  rcases hi with (hdr|(low|high))|cells
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · exact address_of_ptr (b:=q.fork.topDir)
        (Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩)
    · exact address_of_ptr (b:=q.fork.childDir)
        (Option.map_eq_some_iff.mpr ⟨_,q.lowerLevel.data,rfl⟩)
    · exact address_of_nil (Option.map_eq_some_iff.mpr ⟨_,q.extractor.header,rfl⟩)
  · exact cache_address q.currentImage.lowerCache idx.lower_zero low
  · exact cache_address q.currentImage.upperCache idx.upper_zero high
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp cells
  rcases List.mem_append.mp hx with lo|up
  · exact address_of_ptr (Merger.Physical.SourceSplice.Chain.hasPayload q.lowerLevel.level.cells lo).1
  · exact address_of_ptr (Merger.Physical.SourceSplice.Chain.hasPayload q.parent.level.cells up).1


theorem ActiveRow.counted (tagged : ActiveRow K node pt) (ext : Extends J K)
    (hull : HullList d J S X) (th : Thread J node X)
    (where_ : Wire.word J node 0=some (.ptr dir)) (blank : Wire.word J dir 0=some .nil) :
    pt∈S := by
  rcases tagged with ⟨tag,_⟩|tag
  · exact tag.counted hull th ext where_ blank
  exact (tag.not_payload ext where_).elim

theorem ActiveRow.mounted (idx : Operand.Index.Indexed q) (ext : Extends J K)
    (hi : k∈q.issued.ownedRows) (tagged : ActiveRow K k pt) : pt∈S∪T := by
  simp only [Wire.Image.ownedRows,List.mem_append] at hi
  rcases hi with (hdr|(low|high))|cells
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · exact tagged.counted ext q.currentImage.upperHull q.parent.level
        (Option.map_eq_some_iff.mpr ⟨_,q.parent.data,rfl⟩) (idx.upper_zero _ List.mem_cons_self)
    · exact tagged.counted ext q.currentImage.lowerHull q.lowerLevel.level
        (Option.map_eq_some_iff.mpr ⟨_,q.lowerLevel.data,rfl⟩) (idx.lower_zero _ List.mem_cons_self)
    have count := Merger.Physical.SourceSplice.Extends.read ext q.extractor.count
    rcases tagged with ⟨_,ne⟩|⟨_,⟨nil_,_⟩|⟨_,ptr,_⟩⟩
    · exact (ne count).elim
    · cases Option.some.inj (nil_.symm.trans count)
    · cases Option.some.inj (ptr.symm.trans count)
  · exact in_union (tagged.private_ q.currentImage.lowerCache ext idx.lower_zero idx.lower_empty low)
  · have mem := in_union (tagged.private_ q.currentImage.upperCache ext idx.upper_zero idx.upper_empty high)
    rw [Finset.union_empty] at mem
    exact mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp cells
  rcases List.mem_append.mp hx with lo|up
  · rw [tagged.cell ext q.lowerLevel.level.cells lo (q.low _ lo).2]
    exact in_hull q.currentImage.lowerHull lo
  rw [tagged.cell ext q.parent.level.cells up (q.high _ up).2]
  exact in_hull q.currentImage.upperHull up

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
