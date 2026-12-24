module

public import DCH.Hull.ChartBucketRisePatchTrackJoint
import Mathlib.Tactic

/-! Combine a bottom repack with arbitrarily many in-place parent writes. The new chart keeps every old page's two extra fields. -/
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

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}

structure Flight (c : Config) (m : Fleet) (db : DB) (h k : Rows 6) (p : ℕ) : Prop where
  joint : Joint c.registry c.extra c.pages c.page c.point k db.links m
  public_ : Public c k
  registry : ∀i∈BucketMemory.Native.storage c.registry,k.lookup i=h.lookup i
  header : ∀j∈c.pages,j≠p → k.lookup (m j).header=h.lookup (m j).header
  image : ∀j∈images c m,k.lookup j=h.lookup j
  metadata : ∀j∈c.pages,higher k j=higher h j

theorem Flight.follow
    (old : Flight c m db h k p)
    (pass : Tracks c m k q) : Flight c m db h q p := by
  refine ⟨pass.joint old.joint,pass.public_ old.public_,
    fun i hi => (pass.registry old.joint _ hi).trans (old.registry _ hi),
    fun j hj off => (pass.header old.joint hj).trans (old.header j hj off),?_,?_⟩
  · intro j hj
    exact (pass.protected_ old.joint (images_inside _ _ hj)
      (fun hit => (images_off old.joint hj hit).1 rfl)).trans (old.image j hj)
  intro j hj
  rw [←old.metadata _ hj]
  have inside : j∈c.area m :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_,hj,Finset.mem_insert_self ..⟩)
  rcases pass _ inside with eq|⟨_,wire⟩
  · rw [higher,higher,eq]
  obtain ⟨row,w,_,rd,hit,_,_,_,_,four,five⟩ := wire.ports
  rw [higher,higher,rd,hit,Option.map_some,Option.map_some]
  congr 1
  funext i
  fin_cases i
  · exact four
  · exact five

theorem Loaded.flight
    (st : Loaded c post epoch fb x z o a r u b source q frame)
    (made : Built c post epoch fb z a r l u v (b (c.page z.1)) j ord nav side left_ right_ root) :
    Flight post b epoch.db u.heap v.heap (c.page z.1) := by
  let p := c.page z.1
  have joint : Joint post.registry post.extra post.pages post.page post.point u.heap epoch.db.links b :=
    st.old.index.joint
  have member : p∈post.pages := by
    unfold p;rw [←st.g.address _ st.active]
    exact joint.allocated _ ((st.g.active _).mpr (Or.inr st.active))
  have head : a.header=(b p).header := st.reserved.physical.header
  have same_ := (external made st.reserved.private_ joint).2
  have main : (b p).region p⊆ResidentFleet.region post.pages b :=
    fun _ h => Finset.mem_biUnion.mpr ⟨_,member,h⟩
  have other (i) (hi : i∈post.pages) (ne : i≠p) (j) (hj : j∈(b i).region i) :
      v.heap.lookup j=u.heap.lookup j := by
    have off := Finset.disjoint_left.mp (joint.fleet.apart _ hi _ member ne) hj
    apply same_ _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_,hi,hj⟩))
    · exact fun eq => off (eq.symm ▸ Finset.mem_insert_self ..)
    · rw [head];exact fun eq => off (eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  refine ⟨joint_after made st.reserved.private_ joint member rfl head,?_,?_,
    fun j hj off => other j hj off _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)),?_,?_⟩
  · intro i hi
    by_cases same : i=p
    · subst i
      obtain ⟨row,rd,ptr_⟩ := made.page
      intro v' hit x
      obtain rfl := Option.some.inj (hit.symm.trans rd)
      simp [ptr_]
    rw [other _ hi same _ (Finset.mem_insert_self ..)]
    exact st.pub i hi
  · intro i hi
    have off := Finset.disjoint_left.mp joint.apart hi
    apply same_ _ (Finset.mem_union_right _ hi)
    · exact fun eq => off (main (eq.symm ▸ Finset.mem_insert_self ..))
    · rw [head];exact fun eq => off (main (eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
  · intro i hi
    have safe_ := images_off joint hi member
    exact same_ _ (images_inside _ _ hi) safe_.1 (fun eq => safe_.2 (eq.trans head))
  · intro i hi
    by_cases same : i=p
    · subst i;exact made.higher
    rw [higher,higher,other _ hi same _ (Finset.mem_insert_self ..)]

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
