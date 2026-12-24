module

public import DCH.Hull.ChartSlotGroveIndexSoloMount
import Mathlib.Tactic

/-! Restrict the completed terminal heap to the restored caller while excluding all promotion allocations from the child. -/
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

open Parametric
open Outer (Block)


open JoinDelete.Physical.JoinFork (extends_mem)
variable {D L G : Rows 9}

theorem sliced_frame (prior : Extends D H) : Extends (slice L D L) (slice K H L) := by
  intro i r rd
  have live := Finmap.mem_of_lookup_eq_some rd
  obtain ⟨old,h⟩ := slice_keys.mp live
  refine (slice_inside (slice_keys.mpr ⟨old,?_⟩)).trans ((slice_inside live).symm.trans rd)
  exact h.imp (fun keep _ => extends_mem prior (keep old)) id

variable {l r : ℕ} (q : Wire.Mounted (slice L D L) L d S T A B l r child leaf root)

def mount_in (prior : Extends D H)
    (old : ∀i∈q.fork.ownedRows,i∈K.keys → i∈H.keys) :
    Wire.Mounted (slice L D L) (slice K H L) d S T A B l r child leaf root where
  before := q.before
  after_ := q.after_
  issued := q.issued
  extends_ := sliced_frame prior
  fresh_ := q.fresh_
  read := by
    intro i hi
    have loc := (slice_keys (K:=K) (D:=H)).mpr ⟨q.owned_live _ hi,.inl (old i hi)⟩
    exact (slice_inside loc).trans (q.read i hi)
  coords := by
    intro i a b xx yy
    obtain ⟨px,py⟩ := q.coords _ _ _ xx yy
    obtain ⟨r,rd,x⟩ := Option.map_eq_some_iff.mp px
    have base : Base L ⟨0,i,(a,b)⟩ := ⟨_,rd,x,by simpa [Wire.word,FingerTree.Code.read,rd] using py⟩
    obtain ⟨t,tk,tx,ty⟩ := slice_coords K H base
    exact ⟨Option.map_eq_some_iff.mpr ⟨_,tk,tx⟩,Option.map_eq_some_iff.mpr ⟨_,tk,ty⟩⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
