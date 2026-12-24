module

public import DCH.Hull.ChartSlotGroveIndexSlice
public import DCH.Hull.ChartSlotGroveIndexAddress
public import DCH.Hull.ChartSlotGrovePortalScope
import Mathlib.Tactic

/-! The caller's original frames and all fresh merger rows inhabit their corresponding nested heap restrictions. -/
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

open JoinDelete.Physical.JoinFork (extends_mem)
variable {D L : Rows 9}

theorem slice_future (K D J : Rows 9) : Future K D J (slice K D J) := by
  refine ⟨?_,fun _ base => slice_coords _ _ base⟩
  intro i hi f
  rw [Wire.word,FingerTree.Code.read,slice_inside (slice_keys.mpr ⟨hi.1,.inl hi.2⟩)]
  rfl

theorem slice_away (pending : Dormant v J w) (above : Extends H K) :
    ∀i∈v.pair.issued.ownedRows,i∉(slice K v.prior J).keys := by
  intro i hi hit
  rcases (slice_keys.mp hit).2 with included|⟨a,xx⟩
  · exact v.pair.fresh_ _ hi (included (extends_mem above (v.pair.owned_live i hi)))
  exact own_address v hi a ((pending.records _ hi 0 (.inl (by decide))).symm.trans xx)

variable (q : Wire.Mounted (slice K D J) L d S T A B i j child leaf root)

def within (before : Extends D H)
    (owned : ∀i∈q.fork.ownedRows,i∈K.keys → i∈H.keys) :
    Wire.Mounted (slice K D J) (slice K H L) d S T A B i j child leaf root where
  before := q.before
  after_ := q.after_
  issued := q.issued
  extends_ := slice_frame before q.extends_
  fresh_ := q.fresh_
  read := by
    intro i hi
    have loc := (slice_keys (K:=K) (D:=H)).mpr ⟨q.owned_live _ hi,.inl (owned i hi)⟩
    exact (slice_inside loc).trans (q.read i hi)
  coords := by
    intro i a b xx yy
    obtain ⟨px,py⟩ := q.coords _ _ _ xx yy
    obtain ⟨r,rd,x⟩ := Option.map_eq_some_iff.mp px
    have base : Base L ⟨0,i,(a,b)⟩ := ⟨_,rd,x,by simpa [Wire.word,FingerTree.Code.read,rd] using py⟩
    obtain ⟨t,tk,tx,ty⟩ := slice_coords K H base
    exact ⟨Option.map_eq_some_iff.mpr ⟨_,tk,tx⟩,Option.map_eq_some_iff.mpr ⟨_,tk,ty⟩⟩

theorem inside_index (before : Extends D H)
    (owned : ∀i∈q.fork.ownedRows,i∈K.keys → i∈H.keys)
    (index : Indexed q) : Indexed (within q before owned) := index

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
