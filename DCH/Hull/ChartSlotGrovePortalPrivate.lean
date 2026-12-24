module

public import DCH.Hull.ChartSlotGrovePortalSibling
import Mathlib.Tactic

/-! Read the actual linked inputs to classify every private source row and every handle, including hidden handles. -/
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

theorem TaggedRow.located (tagged : TaggedRow K i pt)
    (cell : PayloadAt H i x.point) (ext : Extends H K)
    (shape : ∀n : ℕ,Wire.word H i 2≠some (.scalar n)) : pt=x.point := by
  rcases tagged with ptr|⟨⟨n,num⟩,_⟩
  · exact ptr.unique (cell.more ext)
  have lk := shape n
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (show i∈H.keys by
    obtain ⟨_,hit,_⟩ := cell
    exact read_live hit)
  exact (lk (by simpa [Wire.word,FingerTree.Code.read,rd,ext _ _ rd] using num)).elim

theorem source_mem (c : Wire.SourcesAt H I dir) {r : Bool}
    (hx : x∈if r then c.b else c.a) : x.point∈I.points := by
  change x.point∈I.left.toFinset ∪ I.right.toFinset
  rw [←c.ready.left,←c.ready.right,Finset.mem_union,List.mem_toFinset,List.mem_toFinset]
  cases r
  · exact .inl (List.mem_map_of_mem hx)
  · exact .inr (List.mem_map_of_mem hx)

theorem TaggedRow.private_ (c : Wire.SourcesAt H I dir) (ext : Extends H K)
    (zero : ∀i∈[dir,c.l,c.r],Wire.word H i 0=some .nil)
    (empty : Wire.word H dir 2=some .nil)
    (hi : i∈c.rows) (tagged : TaggedRow K i pt) : pt∈I.points := by
  simp only [Wire.SourcesAt.rows,List.mem_append] at hi
  rcases hi with (hdr|cells)|handles
  · rcases tagged with ⟨_,ptr,_⟩|⟨⟨_,num⟩,_⟩
    · cases Option.some.inj (ptr.symm.trans (Merger.Physical.SourceSplice.Extends.read ext (zero i hdr)))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · cases Option.some.inj (num.symm.trans (Merger.Physical.SourceSplice.Extends.read ext empty))
    · cases Option.some.inj (num.symm.trans (Merger.Physical.SourceSplice.Extends.read ext
        (c.ready.directory.parent false)))
    · cases Option.some.inj (num.symm.trans (Merger.Physical.SourceSplice.Extends.read ext
        (c.ready.directory.parent true)))
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp cells
    obtain ⟨r,mem⟩ : ∃r : Bool,y∈if r then c.b else c.a :=
      (List.mem_append.mp hy).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    have payload : PayloadAt H y.addr y.point := by
      cases r
      · exact chain_payload c.ready.roots.leftSource.cells mem
      · exact chain_payload c.ready.roots.rightSource.cells mem
    obtain ⟨e,he,own,_⟩ := c.ready.members mem
    have eq := tagged.located (x:=y) payload ext (fun _ h => by
      cases Option.some.inj (h.symm.trans ((c.ready.refs e he).2.1 r _ own)))
    exact eq.symm ▸ source_mem c mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp handles
  obtain ⟨⟨b,valid⟩,_,_,mark⟩ := c.ready.refs e he
  obtain ⟨r,y,owner,base⟩ := valid.owned
  obtain ⟨point,_,v,rd,xx,yy⟩ := valid.rows _ _ owner
  have tag : PayloadAt H e.addr y.point := by
    rw [base] at rd
    exact ⟨b,valid.primary,Option.map_eq_some_iff.mpr ⟨_,rd,xx⟩,Option.map_eq_some_iff.mpr ⟨_,rd,yy⟩⟩
  have eq := tagged.located (x:=y) tag ext (fun _ h => by
    have no := Option.some.inj (h.symm.trans mark)
    unfold Merger.Physical.SharedHandle.Creation.markWord at no
    split_ifs at no)
  rw [eq]
  apply source_mem c (r:=r)
  rw [←c.ready.side]
  exact List.mem_filterMap.mpr ⟨e,he,owner⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
