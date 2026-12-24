module

public import DCH.Hull.ChartBucketRiseOperands
import Mathlib.Tactic

/-! One registration, including its exact effects on all earlier
pointers, caller rows, accounting and line endpoints. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}


structure NewPage (c post : Config) (m b : Fleet) (h k : Rows 6) (epoch : Epoch) (i p hd : ℕ) : Prop where
  before : Detached c h m epoch
  slot : Vacant c m h p hd
  unused : ¬c.active i
  added : ∃row,h.lookup p=some row ∧ Added c i p h k epoch.db post.registry row
  config : post=expand c post.registry i p (.ptr p)
  fleet : b=Enrol.extend m p hd


namespace NewPage
variable (step : NewPage c post m b h k epoch i p hd)
include step


theorem detached : Detached post k b epoch := by
  obtain ⟨row,rd,add⟩ := step.added
  rw [step.config,step.fleet]
  exact step.before.added step.slot step.unused rd add _

theorem growth : Growth c post i := by
  obtain ⟨_,_,add⟩ := step.added
  refine ⟨step.unused,add.head_iff,?_,?_,fun _ hi => add.old _ hi⟩
  · rw [step.config];rfl
  · intro j hj
    rw [step.config]
    exact Function.update_of_ne (fun (eq : j=i) => step.unused (eq ▸ hj)) ..

theorem name : post.page=Function.update c.page i p := by
  rw [step.config]
  rfl

theorem pages : post.pages=Insert.insert p c.pages := by rw [step.config];rfl

theorem same (j) (mem : j∈h.keys) (ne : j≠p) : k.lookup j=h.lookup j := by
  obtain ⟨_,_,add⟩ := step.added
  exact add.same j mem ne

theorem saved (live : Preserves q h) (off : p∉q.keys) : Preserves q k :=
  fun _ _ rd => (step.same _ (Finmap.mem_of_lookup_eq_some (live _ _ rd))
    (fun eq => off (eq ▸ Finmap.mem_of_lookup_eq_some rd))).trans (live _ _ rd)

theorem project : PageEditMachine.Kept (Arena.project h) (Arena.project k) := by
  obtain ⟨_,rd,add⟩ := step.added
  exact PairPage.added_project add rd

theorem projected (A : Finset ℕ) :
    PageEditMachine.Kept (Arena.project (mask h A)) (Arena.project (mask k A)) := by
  rw [mask_project,mask_project]
  exact NavigationSpliceRepack.hide step.project A.toList

theorem back : ∃row,k.lookup p=some row ∧ row 4=.ptr (post.registry.nodes.address (.head i)) := by
  obtain ⟨_,_,add⟩ := step.added
  exact ⟨_,add.back,Function.update_self ..⟩

theorem keep (live : Preserves q (frozen c m h)) (off : p∉q.keys) (free : hd∉q.keys) :
    Preserves q (frozen post b k) := by
  obtain ⟨_,_,add⟩ := step.added
  rw [step.config,step.fleet]
  intro j row rd
  have hit := Finmap.mem_of_lookup_eq_some rd
  have stay := live _ _ rd
  have present : j∈(mask h (c.area m)).keys := Finmap.mem_of_lookup_eq_some stay
  rw [mask_keys] at present
  obtain ⟨here,away⟩ := Finset.mem_sdiff.mp present
  have ne : j≠p := fun eq => off (eq ▸ hit)
  have clean := add.free step.slot (.ptr p) here ne (fun eq => free (eq ▸ hit)) away
  rw [frozen,lookup_mask _ clean,add.same _ here ne]
  exact mask_keep _ _ _ _ stay

theorem public_ (old : Public c h) (page : ∀row,h.lookup p=some row → ∀x,row 0≠.scalar x) :
    Public post k := by
  intro j hj
  rw [step.pages] at hj
  rcases Finset.mem_insert.mp hj with rfl|mem
  · obtain ⟨_,rd,add⟩ := step.added
    intro row hit
    obtain rfl := Option.some.inj (hit.symm.trans add.back)
    simpa using (page _ rd)
  · obtain ⟨_,rd,_⟩ := (step.before.joint.fleet.slots j mem).ports
    rw [step.same j (Finmap.mem_of_lookup_eq_some rd) (fun eq => step.slot.new (eq ▸ mem))]
    exact old j mem

theorem images_eq : images post b=images c m := by
  rw [step.config,step.fleet]
  exact images_added step.slot _ _ _

theorem catalog (old : Catalog c source epoch fb) : Catalog post source epoch fb := by
  rw [step.config]
  intro j hj
  obtain ⟨l,r,left,right,lo,hi⟩ := (old j hj).keys
  refine ⟨l,r,?_,?_,lo,hi⟩
  · simpa [Enrol.expand,Registry.Native.moreExtra] using left
  · simpa [Enrol.expand,Registry.Native.moreExtra] using right

theorem continuation (q : Rows 6) (fb : Row) : Continuation c post q q fb := by
  obtain ⟨_,_,add⟩ := step.added
  rw [step.config]
  exact add.continuation _ (fun _ _ rd => rd)

theorem retained : Retained c h k := by
  obtain ⟨_,_,add⟩ := step.added
  exact step.before.retained step.slot add

theorem space : post.space k b≤c.space h m+6 := by
  obtain ⟨_,_,add⟩ := step.added
  rw [step.config,step.fleet]
  exact add.space step.slot _

theorem potential : post.potential b epoch=c.potential m epoch := by
  obtain ⟨w,_,change⟩ := step.added
  have slot := step.slot
  have add : Added (pause c) i p h k (detach epoch).db post.registry w :=
    ⟨change.registry,change.closed,change.live,change.old,change.head,change.back,change.same,change.storage⟩
  have vac : Vacant (pause c) m h p hd := ⟨slot.page,slot.free,slot.blank⟩
  rw [step.config,step.fleet]
  exact add.potential (show At (pause c) h m (detach epoch) from step.before) vac step.unused (.ptr p)

end NewPage
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
