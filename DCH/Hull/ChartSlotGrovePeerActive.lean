module

public import DCH.Hull.ChartSlotGrovePeerCache
public import DCH.Hull.ChartSlotGrovePeerSibling
import Mathlib.Tactic

/-! All rows owned by the current fork except its empty extractor are associated with a live point in that fork. -/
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

theorem cell_active (ex : Extends H K) (ch : Merger.Physical.Chain H 1 X)
    (hx : x∈X) (owner : Wire.word H x.addr 2=some (.ptr node)) : ActiveRow K x.addr x.point := by
  refine .inl ⟨.inl ((chain_payload ch hx).more ex),?_⟩
  intro eq
  cases Option.some.inj (eq.symm.trans (Merger.Physical.SourceSplice.Extends.read ex owner))

theorem header_active (ex : Extends H K) (th : Thread H node X)
    (cnt : Wire.word H node 2=some (.scalar X.length)) (hull : HullList d H S X)
    (hx : x∈X) : ∃q∈S,ActiveRow K node q := by
  obtain ⟨y,hy,tag⟩ := TaggedRow.header th cnt hx
  refine ⟨_,in_hull hull hy,.inl ⟨tag.more ex,?_⟩⟩
  intro eq
  have zero := Word.scalar.inj (Option.some.inj
    ((Merger.Physical.SourceSplice.Extends.read ex cnt).symm.trans eq))
  have pos := List.length_pos_of_mem hx
  exact (Nat.ne_of_gt pos) (by exact_mod_cast zero)

theorem active (v : Layer hs ranks d p H) (ex : Extends H K)
    (hi : i∈v.pair.issued.ownedRows) (ne : i≠v.leaf) : ∃q∈v.lines,ActiveRow K i q := by
  simp only [Wire.Image.ownedRows,List.mem_append] at hi
  rcases hi with (hdr|(low|high))|cells
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|eq
    · exact header_active ex v.pair.parent.level (Option.map_eq_some_iff.mpr ⟨_,v.pair.parent.data,rfl⟩)
        v.pair.currentImage.upperHull v.top
    · exact header_active ex v.pair.lowerLevel.level (Option.map_eq_some_iff.mpr ⟨_,v.pair.lowerLevel.data,rfl⟩)
        v.pair.currentImage.lowerHull v.middle
    exact (ne eq).elim
  · obtain ⟨q,hq,tag⟩ := private_active v.pair.currentImage.lowerCache ex v.index.lower_zero
      v.index.lower_empty v.lower.1.exposed low
    exact ⟨q,in_union hq,tag⟩
  · have mem : p∈(JoinDelete.inputsAt false v.lines ∅).visible := by
      rw [JoinDelete.inputsAt_visible,Finset.union_empty];exact v.hit
    obtain ⟨q,hq,tag⟩ := private_active v.pair.currentImage.upperCache ex v.index.upper_zero
      v.index.upper_empty mem high
    exact ⟨q,by simpa [Layer.lines] using in_union hq,tag⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp cells
  rcases List.mem_append.mp hx with lo|up
  · exact ⟨_,in_hull v.pair.currentImage.lowerHull lo,
      cell_active ex v.pair.lowerLevel.level.cells lo (v.pair.low _ lo).2⟩
  exact ⟨_,in_hull v.pair.currentImage.upperHull up,
    cell_active ex v.pair.parent.level.cells up (v.pair.high _ up).2⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
