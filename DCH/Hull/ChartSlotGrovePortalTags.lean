module

public import DCH.Hull.ChartSlotGrovePortalPrivate
import Mathlib.Tactic

/-! Classify all rows owned by a layer, including its public levels, the two private mergers and the empty extractor leaf. -/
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

structure HeaderFields (v : Layer hs ranks d p H) : Prop where
  lower : ∀i∈[v.pair.fork.childDir,v.pair.fork.lowerCache.l,v.pair.fork.lowerCache.r],
    Wire.word H i 0=some .nil
  upper : ∀i∈[v.pair.fork.topDir,v.pair.fork.upperCache.l,v.pair.fork.upperCache.r],
    Wire.word H i 0=some .nil
  lower_empty : Wire.word H v.pair.fork.childDir 2=some .nil
  upper_empty : Wire.word H v.pair.fork.topDir 2=some .nil

theorem TaggedRow.counted (hull : HullList d H S X) (th : Thread H node X)
    (ext : Extends H K) (where_ : Wire.word H node 0=some (.ptr dir))
    (blank : Wire.word H dir 0=some .nil)
    (marked : TaggedRow K node pt) : pt∈S := by
  rcases marked with ⟨b,addr,xx,_⟩|⟨_,j,front,cell⟩
  · obtain rfl := Word.ptr.inj (Option.some.inj (addr.symm.trans
      (Merger.Physical.SourceSplice.Extends.read ext where_)))
    cases Option.some.inj (xx.symm.trans (Merger.Physical.SourceSplice.Extends.read ext blank))
  have eq := Option.some.inj (front.symm.trans (Wire.thread_head (th.extend ext)))
  cases X with
  | nil => cases eq
  | cons x xs =>
    change Word.ptr j=Word.ptr x.addr at eq
    rw [Word.ptr.inj eq] at cell
    rw [cell.unique ((chain_payload th.cells List.mem_cons_self).more ext)]
    exact in_hull hull List.mem_cons_self

theorem in_union {R : Finset Point} (mem : pt∈(JoinDelete.inputsAt false S R).points) : pt∈S∪R := by
  change pt∈(UpperChain S).toFinset ∪ (UpperChain R).toFinset at mem
  exact Finset.mem_union.mpr ((Finset.mem_union.mp mem).imp
    (fun h => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp h)))
    (fun h => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp h))))

theorem TaggedRow.owned (blank : HeaderFields v) (ext : Extends H K)
    (hi : i∈v.pair.issued.ownedRows) (tagged : TaggedRow K i pt) : pt∈v.lines := by
  simp only [Wire.Image.ownedRows,List.mem_append] at hi
  rcases hi with (hdr|(low|high))|cells
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · exact tagged.counted v.pair.currentImage.upperHull v.pair.parent.level ext
        (Option.map_eq_some_iff.mpr ⟨_,v.pair.parent.data,rfl⟩) (blank.upper _ List.mem_cons_self)
    · exact tagged.counted v.pair.currentImage.lowerHull v.pair.lowerLevel.level ext
        (Option.map_eq_some_iff.mpr ⟨_,v.pair.lowerLevel.data,rfl⟩) (blank.lower _ List.mem_cons_self)
    · rcases tagged with ⟨_,ptr,_⟩|⟨_,_,ptr,_⟩ <;>
        simp [Wire.word,FingerTree.Code.read,ext _ _ v.pair.extractor.header] at ptr <;> cases ptr
  · exact in_union (tagged.private_ v.pair.currentImage.lowerCache ext blank.lower blank.lower_empty low)
  · have mem := in_union (tagged.private_ v.pair.currentImage.upperCache ext blank.upper blank.upper_empty high)
    rw [Finset.union_empty] at mem
    exact mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp cells
  rcases List.mem_append.mp hx with lo|up
  · have hull := v.pair.currentImage.lowerHull
    rw [tagged.located (x:=x) (chain_payload hull.chain lo) ext
      (fun _ h => by cases Option.some.inj (h.symm.trans (v.pair.low _ lo).2))]
    exact in_hull hull lo
  · have hull := v.pair.currentImage.upperHull
    rw [tagged.located (x:=x) (chain_payload hull.chain up) ext
      (fun _ h => by cases Option.some.inj (h.symm.trans (v.pair.high _ up).2))]
    exact in_hull hull up

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
