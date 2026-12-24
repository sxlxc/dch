module

public import DCH.Hull.ChartSlotWirePrivate
public import DCH.Hull.ChartSlotRankRows
import Mathlib.Tactic

/-! Subheaps of nested physical activations, with shared coordinate bases. -/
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
open Lift (trim trim_keys trim_lookup)
open JoinDelete.Physical.JoinFork (extends_mem)

variable {D L : Rows 9} {row : Fin 9 → Word}

/-- Child-frame restriction of the actual heap. The old child frame,
new allocations and every coordinate row survive. -/
def slice (ambient old current : Rows 9) :=
  trim current (current.keys.filter (fun i =>
    (i∈ambient.keys → i∈old.keys) ∨ ∃a,Wire.word current i 0=some (.scalar a)))

theorem slice_keys :
    i∈(slice K D J).keys ↔ i∈J.keys ∧
      ((i∈K.keys → i∈D.keys) ∨ ∃a,Wire.word J i 0=some (.scalar a)) := by
  simp [slice]

theorem slice_inside (hi : i∈(slice K D J).keys) : (slice K D J).lookup i=J.lookup i := by
  have live := slice_keys.mp hi
  rw [slice,trim_lookup,ite_eq_left (Finset.mem_filter.mpr live)]

theorem slice_more (K D J : Rows 9) : Extends (slice K D J) J := by
  intro i row rd
  exact (slice_inside (Finmap.mem_of_lookup_eq_some rd)).symm.trans rd

theorem slice_saved (rd : J.lookup i=some row)
    (keep : i∈K.keys → i∈D.keys) : (slice K D J).lookup i=some row :=
  (slice_inside (slice_keys.mpr ⟨Finmap.mem_of_lookup_eq_some rd,.inl keep⟩)).trans rd

theorem slice_coords (K D : Rows 9) (old : Base J x) : Base (slice K D J) x := by
  obtain ⟨r,rd,a,b⟩ := old
  have active : Wire.word J x.base 0=some (.scalar x.point.1) :=
    Option.map_eq_some_iff.mpr ⟨_,rd,a⟩
  have inside := (slice_keys (K:=K) (D:=D)).mpr ⟨Finmap.mem_of_lookup_eq_some rd,.inr ⟨_,active⟩⟩
  exact ⟨r,(slice_inside inside).trans rd,a,b⟩

theorem slice_frame (outside : Extends D H) (preserved : Extends (slice K D J) L) :
    Extends (slice K D J) (slice K H L) := by
  intro i r rd
  have kept := preserved i r rd
  rcases (slice_keys.mp (Finmap.mem_of_lookup_eq_some rd)).2 with h|⟨a,h⟩
  · exact slice_saved kept (fun hi => extends_mem outside (h hi))
  have eq : J.lookup i=some r := slice_more K D J i r rd
  have active : Wire.word L i 0=some (.scalar a) := by
    rw [Wire.word,FingerTree.Code.read,kept,←eq]
    exact h
  have inside := (slice_keys (K:=K) (D:=H)).mpr ⟨Finmap.mem_of_lookup_eq_some kept,.inr ⟨_,active⟩⟩
  exact (slice_inside inside).trans kept

theorem slice_all (K J : Rows 9) : slice K K J=J := by
  apply Finmap.ext_lookup
  intro i
  simp [slice,Finmap.mem_keys]
  exact fun h => (Finmap.lookup_eq_none.mpr h).symm

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
