module

public import DCH.Hull.ChartSlotOwnerPinSoloMountCommit
import Mathlib.Tactic

/-! Physically write a mounted root through the real packed rank allocator. -/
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

set_option maxRecDepth 4096 in
/-- Final installation on the real six-field heap. The next deletion's
preconditions refer to the rank table, the occupied state and the paired join
from exactly this call. -/
theorem Origin.schedule_runs (ok : Origin J d S T A B l r p side)
    (fork : Wire.Mounted J H d S T A B l r child leaf_ root)
    (v : Tagged hs hp j) (big room fresh_)
    (state : Occupied v d db ids u m w frame T₀ mate)
    (located : ∀x∈v.data.live,Located d T₀ x)
    (before : Extends T₀ J) (fresh : d.base p∉T₀)
    (more : Extends H U)
    (s : Host 24) {z : Rows 6} {μ : ℕ→ℕ}
    (stage : Occupied v d db ids s m z frame U μ)
    (handle : s.reg 16=.ptr root)
    (choice : (plan (degree j) v.data.frame.epoch.head.ranks).retired++
      v.data.frame.epoch.head.free=pick::(v.add p big room fresh_).ret.data.frame.epoch.head.free)
    (lines : ((v.add p big room fresh_).ret.data.frame.epoch.head.blocks.get pick).lines=S∪T)
    (out : PointsTo d U (s.reg 16) ((v.add p big room fresh_).ret.data.frame.epoch.head.blocks.get pick))
    (live : p∈(v.add p big room fresh_).ret.data.live) :
    let b := (v.add p big room fresh_).ret
    ∃t y K next k e js,(compile schedule).Runs s t (1505*(j+1)+49) (s.size+4) ∧
      Occupied b d e js t k y frame K next ∧ Kept U z μ K y next ∧
      Committed v b db e js m k pick (s.reg ∘ reg) (t.reg ∘ reg) ∧
      ∃witness : Wire.Mounted (workspace J K k) K d S T A B l r child leaf_ root,
        ∃issued : At b p live e k witness side, Context issued (workspace T₀ K k) := by
  obtain ⟨t,y,K,next,k,e,js,a,run,finish,kept,change,safe,commit_⟩ :=
    packed_schedule v p big room fresh_ s stage.start stage.state stage.rank
  have same : pick=a := (List.cons.inj (choice.symm.trans commit_.carried)).1
  subst a
  have all_ := next_roots p big room fresh_ stage commit_ change safe out
  exact ⟨t,y,K,next,k,e,js,run,⟨finish,commit_.state,change.tracks,
    fun i hi => (all_ i hi).1,fun i hi => (all_ i hi).2⟩,kept,commit_,
    fork.ranked (state.rank.more before) more change safe,
    ok.installed fork v big room fresh_ state located before fresh more change safe commit_ handle lines live⟩


end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
