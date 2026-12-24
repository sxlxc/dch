module

public import DCH.Hull.ChartSlotPublishAdmission
import Mathlib.Tactic

/-! The rank program can retarget owner fields zero and one during promotion. The reverse link and the descriptor in the frame are unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {ps : List Merger.Physical.Cell} {link : Word} {h' : Rows 6}

theorem preserves_frame (eq : k=w ∪ (book ∪ frame)) (apart : w.Disjoint (book ∪ frame))
    (sep : book.Disjoint frame) : Preserves frame k := by
  rw [eq]
  exact Writer.preserve (First.recover sep) (First.recover apart)

theorem restore_stored (old : Lines.Stored c frame ln T) (keep : Preserves frame k) :
    Lines.Stored c k ln T := by
  refine ⟨old.registry.mono ?_,old.closed,old.bound⟩
  intro i v hv
  obtain ⟨u,hit⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (old.registry.loc_live i hv))
  exact (keep _ _ hit).trans hit.symm

theorem restore_cells (old : Lines.Cells c T h' book g) (stored : Lines.Stored c frame ln T)
    (before : Preserves frame h') (after : Preserves frame k) (store : Preserves book' k)
    (more : Owner.Planted g ps link book book') :
    Lines.Cells c T k book' g := by
  refine ⟨store,?_,?_⟩
  · intro l hl
    apply old.apart l
    change l∈book'.keys at hl
    rw [more.keys] at hl;exact hl
  · intro q hq
    obtain ⟨active,⟨z,read,handle⟩,u,rd,back⟩ := old.all_ q hq
    have mem : Lines.name c T q∈frame.keys := stored.registry.loc_live none active
    obtain ⟨v,hr⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    have at_ := (after _ _ hr).trans ((before _ _ hr).symm.trans read)
    refine ⟨active,⟨z,at_,handle⟩,?_⟩
    obtain ⟨fresh,hit,kept⟩ := more.preserve rd
    exact ⟨fresh,hit,(kept 4 (by decide)).trans back⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
