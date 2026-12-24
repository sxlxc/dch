module

public import DCH.Hull.ChartSlotGrovePeerPreserved
import Mathlib.Tactic

/-! Transport an untouched fork to the actual post-call rows while retaining the original indexed merger images. -/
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

variable {R : Finset Point}
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)

theorem owned_same (old : Extends J K) (idx : Operand.Index.Indexed q)
    (sep : Disjoint (S∪T) R) (out : Sound K L R) (hi : k∈q.issued.ownedRows) :
    (slice K J L).lookup k=J.lookup k := by
  have kept := q.owned_live k hi
  have off : ∀p∈R,¬ActiveRow K k p := fun _ hp tag =>
    Finset.disjoint_left.mp sep (tag.mounted idx old hi) hp
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp kept
  rw [rd]
  exact lookup_of_fields fun f =>
    (protected_row old kept out off f (.inr (mounted_address idx hi))).trans
      (Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩)

def peer (q : Mounted H J d S T A B i j child leaf root)
    (old : Extends J K) (idx : Operand.Index.Indexed q)
    (sep : Disjoint (S∪T) R) (out : Sound K L R) :
    Mounted (slice K H L) (slice K J L) d S T A B i j child leaf root where
  before := q.before
  after_ := q.after_
  issued := q.issued
  extends_ := slice_frame q.extends_ (slice_more K H L)
  fresh_ := by
    intro a ha live
    rcases (slice_keys.mp live).2 with earlier|⟨b,coord⟩
    · exact q.fresh_ a ha (earlier (extends_mem old (q.owned_live _ ha)))
    have eq := owned_same old idx sep out ha
    rw [slice_inside (slice_keys.mpr ⟨(slice_keys.mp live).1,.inr ⟨b,coord⟩⟩)] at eq
    apply mounted_address idx ha b
    rw [Wire.word,FingerTree.Code.read,←eq]
    exact coord
  read := fun _ ha => (owned_same old idx sep out ha).trans (q.read _ ha)
  coords := by
    intro a x y xx yy
    obtain ⟨u,v⟩ := q.coords a x y xx yy
    obtain ⟨r,rd,eq⟩ := Option.map_eq_some_iff.mp u
    have base : Base J ⟨0,a,(x,y)⟩ := ⟨r,rd,eq,by simpa [Wire.word,FingerTree.Code.read,rd] using v⟩
    obtain ⟨b,hb,c,e⟩ := out.point_at old base
    exact ⟨Option.map_eq_some_iff.mpr ⟨_,hb,c⟩,Option.map_eq_some_iff.mpr ⟨_,hb,e⟩⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
