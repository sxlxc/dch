module

public import DCH.Hull.ChartBucketFitShieldSplice
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Secondary tree nodes may contain scalars in either field. The
routing view hides the live images and retains each resident header.
A header has a tree pointer only into its own image. A null tree root
forces an empty input list by completeness of its upper chain. -/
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

open PairPage (Bare mask mask_lookup mask_keys mask_keep mask_project hidden)
open Incremental.ResidentBase (Image Stored)

def images (c : Config) (m : Fleet) :=
  c.pages.biUnion fun p => (m p).image.rows

def Public (c : Config) (h : Rows 6) :=
  ∀j∈c.pages,∀v,h.lookup j=some v → ∀x,v 0≠.scalar x

theorem images_inside (c : Config) (m : Fleet) : images c m⊆c.area m := by
  intro i hi
  obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨p,hp,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)⟩)

theorem no_images (old : Bare c h m) : images c m=∅ := by
  ext i
  simp only [images,Finset.mem_biUnion,Finset.notMem_empty,iff_false]
  rintro ⟨j,hj,mem⟩
  rw [(old j hj).1] at mem
  exact Finset.notMem_empty _ mem

theorem images_off (old : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    {i p} (hi : i∈images c m) (hp : p∈c.pages) : i≠p ∧ i≠(m p).header := by
  obtain ⟨j,hj,mem⟩ := Finset.mem_biUnion.mp hi
  by_cases eq : j=p
  · subst j
    have base := old.fleet.slots _ hp
    exact ⟨fun eq => base.resident_external (eq ▸ mem),fun eq => base.header_external (eq ▸ mem)⟩
  have off := Finset.disjoint_left.mp (old.fleet.apart j hj p hp eq)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem))
  exact ⟨fun eq => off (eq.symm ▸ Finset.mem_insert_self ..),
    fun eq => off (eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))⟩

theorem images_kept (old : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    {p} (hp : p∈c.pages) (head : a.header=(m p).header) (safe : Private c m p a) :
    images c m⊆(a.kept p h).keys := by
  intro i hi
  obtain ⟨ne,off⟩ := images_off old hi hp
  have mem := images_inside _ _ hi
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (old.live mem)
  exact Finmap.mem_of_lookup_eq_some ((a.outside p h (safe _ mem ne
    (fun eq => off (eq.trans head)))).trans rd)

theorem mask_empty (h : Rows 6) : mask h ∅=h := by
  apply Finmap.ext_lookup
  intro i
  simp [mask_lookup]

theorem mask_subset {A B : Finset ℕ} (le : A⊆B) (h : Rows 6) :
    Preserves (mask h B) (mask h A) := by
  intro i v read
  rw [mask_lookup] at read ⊢
  split at read
  · contradiction
  · rename_i n
    exact (ite_eq_right (fun hi => n (le hi))).trans read

theorem mask_twice {A B : Finset ℕ} (le : A⊆B) (h : Rows 6) :
    mask (mask h A) B=mask h B := by
  apply Finmap.ext_lookup
  intro i
  simp only [mask_lookup]
  split
  · rfl
  · rename_i hi;exact ite_eq_right (fun a => hi (le a))

theorem vacant {v : Image} (state : Stored h v) (nil_ : v.root=.nil) : v.list=.nil := by
  have no : upperVertices v.points=∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨q,mem,_⟩ := state.geometry.complete _ hp
    unfold Image.root at nil_
    cases eq : v.chart.tree <;> rw [eq] at mem nil_
    · simp [Columns.TreeMachine.contents,RBTree.RBNode.map] at mem
    · cases nil_
  unfold Image.list
  cases eq : v.inputs with
  | nil => rfl
  | cons p xs =>
    have hp : p.point∈v.points := by simp [Image.points,eq]
    have hit := subset_upperClosure (↑v.points : Set Point) hp
    rw [←upperClosure_upperVertices,no,upperClosure_empty] at hit
    exact False.elim hit

theorem target {v : Image} (state : Stored h v) (ptr : v.root=.ptr j) : j∈v.rows := by
  have mem : j∈Columns.TreeMachine.names v.chart.tree := by
    unfold Image.root at ptr
    cases eq : v.chart.tree <;> rw [eq] at ptr
    · cases ptr
    · obtain rfl := Word.ptr.inj ptr
      exact Finset.mem_insert_self ..
  exact Finset.mem_union_right _ (state.index.local_ (Finset.mem_union_left _ mem))

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
