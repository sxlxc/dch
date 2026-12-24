module

public import DCH.Hull.ChartBucketEnrol
import Mathlib.Tactic

/-! Extend the common fleet and the update registry at an unused logical
address. Heap names are chosen by allocation. Dormant owners carry no
points or history, even when the other heaps are populated. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Enrol
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open Registry.Native (moreExtra)
open BucketMemory.Native (storage loc_mem Joint Aligned)
open Incremental.ResidentBase (Image Stored emptyImage)
open ResidentFleet (Slot region)
open scoped Classical

abbrev Book := Registry.Native.Directory
def expand (c : Config) (d : Book) (u r : ℕ) (root : Word) : Config :=
  {c with registry := d,extra := moreExtra c.extra (.head u),pages := insert r c.pages, page := Function.update c.page u r,root := root}

def start (a : ℕ) : Slot := ⟨a,emptyImage,0⟩
def extend (m : Fleet) (r a : ℕ) := Function.update m r (start a)

structure Vacant (c : Config) (m : Fleet) (h : Rows 6) (r a : ℕ) : Prop where
  page : SecondaryHeader.At h r a emptyImage 0
  free : r∉c.area m
  blank : a∉c.area m

variable {c : Config} {m : Fleet} {h k : Rows 6} {epoch : Epoch} {u r a : ℕ} {d : Book}
variable {row : Fin 6→Word} {db : DB}

@[simp] theorem empty_rows : emptyImage.rows=∅ := by
  simp [Image.rows,emptyImage,Incremental.ResidentBase.emptyChart,Incremental.ResidentBase.footprint]

@[simp] theorem start_region : (start a).region r={r,a} := by
  simp [start,Slot.region,SecondaryHeader.names]

theorem Vacant.new (v : Vacant c m h r a) : r∉c.pages := by
  intro hr
  exact v.free (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_insert_self ..⟩))

theorem Vacant.fresh (v : Vacant c m h r a) (old : At c h m epoch) (j) (hj : c.active j) :
    c.page j≠r := fun eq => v.new (eq ▸ old.joint.allocated j hj)

theorem Vacant.region' (v : Vacant c m h r a) :
    region (insert r c.pages) (extend m r a)=insert r (insert a (region c.pages m)) := by
  have same : region c.pages (extend m r a)=region c.pages m := by
    apply Finset.biUnion_congr rfl
    intro i hi
    rw [extend,Function.update_of_ne (fun (eq : i=r) => v.new (eq ▸ hi))]
  change (insert r c.pages).biUnion (fun i => (extend m r a i).region i)=_
  unfold region at same ⊢
  rw [Finset.biUnion_insert,same]
  simp [extend]

theorem Vacant.fleet (v : Vacant c m h r a) (old : At c h m epoch)
    (add : Added c u r h k epoch.db d row) (read : h.lookup r=some row) :
    ResidentFleet.Rep k (insert r c.pages) (extend m r a) := by
  have kept : ∀i∈c.area m,k.lookup i=h.lookup i := fun i hi =>
    add.same _ (old.joint.live hi) (fun eq => v.free (eq ▸ hi))
  have orig := (old.joint.mono kept).fleet
  have ext_ (i) (hi : i∈c.pages) : extend m r a i=m i :=
    Function.update_of_ne (fun (eq : i=r) => v.new (eq ▸ hi)) ..
  have pair (i) (hi : i∈c.pages) : Disjoint ((extend m r a r).region r) ((extend m r a i).region i) := by
    rw [ext_ _ hi,extend,Function.update_self,start_region]
    apply Finset.disjoint_right.mpr
    intro x hx
    have mem : x∈c.area m := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact fun eq => eq.elim (fun eq => v.free (eq ▸ mem)) (fun eq => v.blank (eq ▸ mem))
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with eq|present
    · subst i
      rw [extend,Function.update_self]
      obtain ⟨p,rd,first,second⟩ := v.page.ports
      obtain rfl := Option.some.inj (read.symm.trans rd)
      obtain ⟨hdr,hd,spec⟩ := v.page.header
      refine ⟨⟨_,add.back,?_,?_⟩,⟨_,(add.same _ (Finmap.mem_of_lookup_eq_some hd)
        v.page.distinct.symm).trans hd,spec⟩,Stored.empty _,v.page.distinct,
        v.page.resident_external,v.page.header_external,v.page.count⟩
      · simpa [start] using first
      · simpa [start] using second
    · rw [ext_ _ present];exact orig.slots _ present
  · intro i hi j hj ne
    rcases Finset.mem_insert.mp hi with eq|present
    · subst i;exact pair j ((Finset.mem_insert.mp hj).resolve_left (Ne.symm ne))
    · rcases Finset.mem_insert.mp hj with eq|hit
      · subst j;exact (pair _ present).symm
      · rw [ext_ _ present,ext_ _ hit];exact orig.apart _ present _ hit ne

theorem Added.head_iff (add : Added c u r h k db d row) (j : ℕ) :
    Ref.head j∈d.nodes.live ↔ j=u ∨ c.active j := by
  simp only [add.live,Finset.mem_insert,Ref.head.injEq,Config.active]

theorem Added.line_iff (add : Added c u r h k db d row) (i : ℕ) :
    Ref.line i∈d.nodes.live ↔ c.line i := by simp [add.live,Config.line]

theorem Added.page (add : Added c u r h k epoch.db d row) (old : At c h m epoch)
    (v : Vacant c m h r a) (read : h.lookup r=some row) (unused : ¬c.active u) :
    Joint d (moreExtra c.extra (.head u)) (insert r c.pages) (Function.update c.page u r)
      c.point k epoch.db.links (extend m r a) := by
  have kept : ∀i∈c.area m,k.lookup i=h.lookup i := fun i hi =>
    add.same _ (old.joint.live hi) (fun eq => v.free (eq ▸ hi))
  have labels := (old.joint.mono kept).labels
  have away (j) (hj : c.active j) : j≠u := fun eq => unused (eq ▸ hj)
  refine ⟨add.registry,add.closed,⟨?_,?_⟩,v.fleet old add read,?_,?_⟩
  · intro j hj
    rcases (add.head_iff j).mp hj with eq|mem
    · subst j;rw [Function.update_self];exact add.head
    · rw [add.old _ mem,Function.update_of_ne (away _ mem)]
      exact labels.heads _ mem
  · intro i hi
    have mem := (add.line_iff i).mp hi
    rw [add.old _ mem];exact labels.points _ mem
  · obtain ⟨F,_,clear,_,used⟩ := add.storage
    rw [used,v.region']
    apply Finset.disjoint_right.mpr
    intro i hi
    have live : i∈h.keys := by
      rw [←v.region'] at hi
      obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hi
      rcases Finset.mem_insert.mp hj with eq|mem
      · subst j;rw [extend,Function.update_self] at hx;exact ResidentFleet.slot_live (v:=start a) v.page hx
      · rw [extend,Function.update_of_ne (fun (eq : j=r) => v.new (eq ▸ mem))] at hx
        exact ResidentFleet.slot_live (old.joint.fleet.slots _ mem) hx
    intro hit
    have cell := (Finset.mem_union.mp hit).resolve_right (Finset.disjoint_left.mp clear live)
    rcases Finset.mem_insert.mp hi with eq|other
    · subst i;exact v.free (Finset.mem_union_right _ cell)
    · rcases Finset.mem_insert.mp other with eq|mem
      · subst i;exact v.blank (Finset.mem_union_right _ cell)
      · exact Finset.disjoint_left.mp old.joint.apart cell mem
  · intro j hj
    rcases (add.head_iff j).mp hj with eq|mem
    · subst j;simp
    · rw [Function.update_of_ne (away _ mem)]
      exact Finset.mem_insert_of_mem (old.joint.allocated _ mem)

theorem dormant (old : At c h m epoch) (unused : ¬c.active u) :
    BucketMemory.contents epoch.db u=∅ ∧ (epoch.db.heaps u).epoch.history=0 ∧
    (Registry.extra epoch.db.links u).card=0 := by
  have count : epoch.db.links.actual.count u=0 :=
    Registry.Native.unused_count (k:=.actual) old.joint.registry unused
  have card := (count_eq old.valid old.distinct u).trans count
  have live : (BucketMemory.contents epoch.db u).card=(epoch.db.heaps u).epoch.live := (old.valid.2.1 u).2.1
  have density := (epoch.db.heaps u).epoch.density
  obtain ⟨size,_,_,_,sum⟩ := Registry.populations old.valid.1 u
  exact ⟨Finset.card_eq_zero.mp card,by omega,by omega⟩

theorem Added.aligned (add : Added c u r h k epoch.db d row) (old : At c h m epoch)
    (v : Vacant c m h r a) (unused : ¬c.active u) :
    Aligned d (Function.update c.page u r) (extend m r a) epoch.db := by
  have away (j) (hj : c.active j) : j≠u := fun eq => unused (eq ▸ hj)
  constructor
  · intro i hi j hj eq
    rcases (add.head_iff i).mp hi with ei|oi <;> rcases (add.head_iff j).mp hj with ej|oj
    · exact ei.trans ej.symm
    · subst i;rw [Function.update_self,Function.update_of_ne (away _ oj)] at eq
      exact (v.fresh old _ oj eq.symm).elim
    · subst j;rw [Function.update_self,Function.update_of_ne (away _ oi)] at eq
      exact (v.fresh old _ oi eq).elim
    · rw [Function.update_of_ne (away _ oi),Function.update_of_ne (away _ oj)] at eq
      exact old.aligned.injective oi oj eq
  · intro j hj
    rcases (add.head_iff j).mp hj with eq|mem
    · subst j
      obtain ⟨none,zero,_⟩ := dormant old unused
      simp [none,zero,ResidentCommands.summary,extend,start,Image.points,emptyImage]
    · rw [Function.update_of_ne (away _ mem),←old.aligned.slots j mem]
      simp only [ResidentCommands.summary,extend,Function.update_of_ne (v.fresh old j mem)]

end DCH.Primal.Physical.ChartIndex.Buckets.Enrol
