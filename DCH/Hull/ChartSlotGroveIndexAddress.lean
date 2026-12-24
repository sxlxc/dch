module

public import DCH.Hull.ChartSlotGroveIndexRemount
public import DCH.Hull.ChartSlotWireSnapshot
import Mathlib.Tactic

/-! Directory tags distinguish every row owned by a sleeping pair from the coordinate bases shared with its children. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Merger.Physical (Cell)

def Address (H : Rows 9) (i : ℕ) :=
  ∀a,Wire.word H i 0≠some (.scalar a)

theorem address_of_ptr {b} (ptr : Wire.word H i 0=some (.ptr b)) :
    Address H i := by
  intro a h
  cases Option.some.inj (h.symm.trans ptr)

theorem address_of_nil (blank : Wire.word H i 0=some .nil) :
    Address H i := by
  intro a h
  cases Option.some.inj (h.symm.trans blank)

theorem cache_address (cache : Wire.SourcesAt J I dir)
    (blank : ∀i∈[dir,cache.l,cache.r],Wire.word J i 0=some .nil)
    (hi : i∈cache.rows) : Address J i := by
  simp only [Wire.SourcesAt.rows,List.mem_append] at hi
  rcases hi with (header|cells)|handles
  · exact address_of_nil (blank _ header)
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp cells
    have payload := (List.mem_append.mp hx).elim
      (fun m => Merger.Physical.SourceSplice.Chain.hasPayload cache.ready.roots.leftSource.cells m)
      (fun m => Merger.Physical.SourceSplice.Chain.hasPayload cache.ready.roots.rightSource.cells m)
    exact address_of_ptr payload.1
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp handles
    obtain ⟨_,valid⟩ := (cache.ready.refs _ he).1
    exact address_of_ptr valid.primary

theorem own_address (v : Layer hs ranks d p H) (hi : i∈v.pair.issued.ownedRows) :
    Address H i := by
  simp only [Wire.Image.ownedRows,List.mem_append] at hi
  rcases hi with (hdr|(low|high))|cells
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · exact address_of_ptr (b:=v.pair.fork.topDir)
        (Option.map_eq_some_iff.mpr ⟨_,v.pair.parent.data,rfl⟩)
    · exact address_of_ptr (b:=v.pair.fork.childDir)
        (Option.map_eq_some_iff.mpr ⟨_,v.pair.lowerLevel.data,rfl⟩)
    · exact address_of_nil (Option.map_eq_some_iff.mpr ⟨_,v.pair.extractor.header,rfl⟩)
  · exact cache_address v.pair.currentImage.lowerCache v.index.lower_zero low
  · exact cache_address v.pair.currentImage.upperCache v.index.upper_zero high
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp cells
  rcases List.mem_append.mp hx with lo|up
  · exact address_of_ptr (Merger.Physical.SourceSplice.Chain.hasPayload v.pair.lowerLevel.level.cells lo).1
  · exact address_of_ptr (Merger.Physical.SourceSplice.Chain.hasPayload v.pair.parent.level.cells up).1

theorem private_base (pending : Dormant v J w) (payload : Base J x) :
    x.base∉v.pair.issued.ownedRows := by
  obtain ⟨r,rd,h,_⟩ := payload
  intro hi
  have xx : Wire.word J x.base 0=some (.scalar x.point.1) :=
    Option.map_eq_some_iff.mpr ⟨_,rd,h⟩
  exact own_address v hi _ ((pending.records _ hi 0 (.inl (by decide))).symm.trans xx)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
