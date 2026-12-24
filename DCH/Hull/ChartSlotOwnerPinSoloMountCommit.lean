module

public import DCH.Hull.ChartSlotOwnerPinSoloMountLeaf
import Mathlib.Tactic

/-! From the actual rank-commit record, recover the leaf's selected slot and the protected older blocks of the next deletion. -/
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

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}


open Merger.Physical.SourceSplice (Thread)
open Wire (workspace workspace_frame workspace_shield)
open Merger.Physical (Cell)
open JoinDelete.Physical (JoinFork.extends_mem)
variable {T₀ U : Rows 9} {k : Rows 6} {node : ℕ}

variable {u : Host 24} {e : Slot.Table (epochHeight j)}
  {pick : Route (epochHeight j)} {arg result : Fin 24 → Word}

theorem target_inserted (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (state : Occupied v d db ids u m w frame T₀ mate)
    (commit_ : Committed v (v.add p big room fresh_).ret db e js m k pick arg result)
    (live : p∈(v.add p big room fresh_).ret.data.live) :
    Slot.target (v.add p big room fresh_).ret p live=pick := by
  by_contra ne
  have rest := (added_shape v p big room fresh_ state.state commit_.carried).2.2
  obtain ⟨_,eq⟩ := rest _ (Slot.target_active _ _ live) ne
  have member := target_member _ _ live
  rw [eq] at member
  exact fresh_ (Lifted.slot_subset v.data.frame _ member)

theorem Origin.installed (ok : Origin J d S T A B l r p side)
    (fork : Wire.Mounted J H d S T A B l r child leaf_ root)
    (v : Tagged hs hp j) (big room fresh_)
    (state : Occupied v d db ids u m w frame T₀ mate)
    (located : ∀x∈v.data.live,Located d T₀ x)
    (before : Extends T₀ J) (fresh : d.base p∉T₀)
    (more : Extends H U) (change : FrameChange m k U K) (safe : Shield U K)
    (commit_ : Committed v (v.add p big room fresh_).ret db e js m k pick arg result)
    (handle : arg 16=.ptr root)
    (lines : ((v.add p big room fresh_).ret.data.frame.epoch.head.blocks.get pick).lines=S∪T)
    (live : p∈(v.add p big room fresh_).ret.data.live) :
    let b := (v.add p big room fresh_).ret
    let witness := fork.ranked (state.rank.more before) more change safe
    ∃issued : At b p live e k witness side, Context issued (workspace T₀ K k) := by
  have chosen := target_inserted v p big room fresh_ state commit_ live
  have after := ok.ranked fork more safe k
  have header : (content k e (Slot.target (v.add p big room fresh_).ret p live)).block=.ptr root := by
    rw [chosen,commit_.roots];exact handle
  have Tsub := before.trans (fork.extends_.trans more)
  have keep := workspace_shield Tsub safe k
  have rows := workspace_frame Tsub change
  have old_ := ok.separate fork before state.start.ready.1 fresh state.rank more change safe
  refine ⟨⟨header,by rw [chosen];exact lines,after.src,after.lhs,after.rhs,after.source,
    after.single,after.outside⟩,old_,rows.tracks,?_,?_⟩
  · intro r hr ne
    rw [chosen] at ne
    obtain ⟨was,same⟩ := (added_shape v p big room fresh_ state.state commit_.carried).2.2 r hr ne
    rw [same,commit_.kept _ (state.state.ready.rank.names _ was) ne]
    exact (keep.root rows (state.roots _ was) (state.empty _ was)).1
  · intro x hx ne
    have cells : (v.add p big room fresh_).ret.data.live=Insert.insert p v.data.live :=
      (v.data.frame.add p big room fresh_).geometry
    rw [cells] at hx
    exact keep.located (located _ ((Finset.mem_insert.mp hx).resolve_left ne))


end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
