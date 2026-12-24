module

public import DCH.Hull.ChartBucketPairBuild
import Mathlib.Tactic

/-! Select the immutable routing footprint when starting the first
nontrivial hierarchy. Empty secondary headers and incidence rows can
be excluded by inspecting their shapes. The argument uses the actual
first pointer of a registry descriptor and its referenced link row. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.PairPage
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native (Joint storage)
open Incremental.ResidentBase (emptyImage)
open BucketMemory.Native.Historical (Preserves SideAt)
open scoped Classical

def mask (h : Rows F) (S : Finset ℕ) := Arena.clearedRows h S.toList

def Shell (h : Rows 4) (row : Fin 4→Word) :=
  (row 0=.nil ∧ row 1=.nil ∧ row 2=.nil) ∨
  ∃i j p z,row 0=.ptr i ∧ row 1=.ptr j ∧ h.lookup i=some p ∧ p 0=.ptr z

def Plain (h : Rows 4) (S : Finset ℕ) :=
  ∀j∈S,∀row,h.lookup j=some row → Shell h row

def Opaque (h : Rows 4) (S : Finset ℕ) :=
  ∀j∈S,∀row,h.lookup j=some row → ∀x,row 0≠.scalar x ∧ row 1≠.scalar x

def Bare (c : Config) (h : Rows 6) (m : Fleet) :=
  ∀j∈c.pages,(m j).image=emptyImage ∧ ∀v,h.lookup j=some v → ∀x,v 0≠.scalar x

variable {h k : Rows 6} {S : Finset ℕ} {c : Config} {m : Fleet} {db : DB}

theorem mask_lookup {F} (h : Rows F) (S : Finset ℕ) (j) :
    (mask h S).lookup j=if j∈S then none else h.lookup j := by
  simp only [mask,Arena.clearedRows_lookup,Finset.mem_toList]

theorem mask_keys {F} (h : Rows F) (S : Finset ℕ) : (mask h S).keys=h.keys\S := by
  ext j
  simp only [Finmap.mem_keys,Finmap.mem_iff,mask_lookup,Finset.mem_sdiff]
  by_cases hj : j∈S <;> simp [hj]

theorem mask_keep (h : Rows 6) (S : Finset ℕ) : Preserves (mask h S) h := by
  intro j row read
  rw [mask_lookup] at read
  split at read <;> simp_all

theorem mask_project (h : Rows 6) (S : Finset ℕ) :
    Arena.project (F:=4) (mask h S)=mask (Arena.project h) S := by
  apply Finmap.ext_lookup;intro i
  simp only [Arena.project_lookup,mask_lookup]
  by_cases hi : i∈S <;> simp [hi]

theorem registry_plain {D e p point links}
    (old : Joint c.registry e D p point h links m) :
    Plain (Arena.project h) (storage c.registry) := by
  intro j hj row read
  obtain ⟨lane,r,hr,rfl⟩ := (Enrol.storage_iff _ _).mp hj
  right
  cases lane with
  | none =>
    obtain ⟨v,rd,slots⟩ := old.registry.descriptors r hr
    obtain rfl := Option.some.inj (read.symm.trans (LeafPage.data rd))
    exact ⟨_,_,_,_,slots .actual,slots .canonical,LeafPage.data (old.registry.lanes .actual _ hr),rfl⟩
  | some lane =>
    have at_ := old.registry.lanes lane r hr
    have live := (old.closed lane).1.sends _ hr
    obtain rfl := Option.some.inj (read.symm.trans (LeafPage.data at_))
    exact ⟨_,_,_,_,rfl,rfl,LeafPage.data (old.registry.lanes lane _ live),rfl⟩

theorem plain (old : Joint c.registry c.extra c.pages c.page c.point h db.links m) (bare : Bare c h m) :
    Plain (Arena.project h) (c.area m\c.pages) := by
  intro j hj row read
  obtain ⟨inside,off⟩ := Finset.mem_sdiff.mp hj
  rcases Finset.mem_union.mp inside with reg_|links
  · obtain ⟨r,hr,mem⟩ := Finset.mem_biUnion.mp reg_
    have ne : j≠r := fun eq => off (eq ▸ hr)
    have eq : j=(m r).header := by
      simpa [ResidentFleet.Slot.region,SecondaryHeader.names,(bare _ hr).1,ne] using mem
    subst j
    obtain ⟨v,rd,x,y,z,_⟩ := (old.fleet.slots r hr).header
    obtain rfl := Option.some.inj (read.symm.trans (LeafPage.data rd))
    rw [(bare _ hr).1] at x y z
    exact Or.inl ⟨x,y,z⟩
  · exact registry_plain (c:=c) old _ links _ read

theorem Plain.opaque {g : Rows 4} (p : Plain g S) : Opaque g S := by
  intro j hj v rd x
  rcases p _ hj _ rd with ⟨nil_,zero,_⟩|⟨i,j,_,_,first,second,_⟩
  · simp [nil_,zero]
  · simp [first,second]

theorem opaque_ (old : Joint c.registry c.extra c.pages c.page c.point h db.links m) (bare : Bare c h m) :
    Opaque (Arena.project h) (c.area m) := by
  intro j hj row rd x
  by_cases mem : j∈c.pages
  · obtain ⟨v,read,ptr,_⟩ := (old.fleet.slots _ mem).ports
    obtain rfl := Option.some.inj (rd.symm.trans (LeafPage.data read))
    exact ⟨(bare _ mem).2 _ read _,fun eq => Word.noConfusion (ptr.symm.trans eq)⟩
  · exact (plain old bare).opaque _ (Finset.mem_sdiff.mpr ⟨hj,mem⟩) _ rd _

theorem Bare.mono (old : Bare c h m) (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (keep : Preserves h k) : Bare c k m := by
  intro j hj
  obtain ⟨v,rd,_⟩ := (joint.fleet.slots _ hj).ports
  refine ⟨(old _ hj).1,?_⟩
  intro p hit
  obtain rfl := Option.some.inj (hit.symm.trans (keep _ _ rd))
  exact (old _ hj).2 _ rd

theorem added_project {u r d row} (add : Enrol.Added c u r h k db d row)
    (rd : h.lookup r=some row) :
    PageEditMachine.Kept (Arena.project h) (Arena.project k) := by
  intro j v hit
  by_cases eq : j=r
  · subst j
    obtain rfl := Option.some.inj (hit.symm.trans (LeafPage.data rd))
    apply (LeafPage.data add.back).trans
    apply congrArg some
    funext i;fin_cases i <;> rfl
  · obtain ⟨w,read,rfl⟩ := LeafPage.Numeric.physical hit
    exact LeafPage.data ((add.same _ (Finmap.mem_of_lookup_eq_some read) eq).trans read)

theorem Bare.added {u r d row a} (old : Bare c h m)
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (add : Enrol.Added c u r h k db d row) (vacant : Enrol.Vacant c m h r a)
    (root : Word) (ok : ∀x,row 0≠.scalar x) :
    Bare (Enrol.expand c d u r root) k (Enrol.extend m r a) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with eq|mem
  · subst j
    refine ⟨by rw [Enrol.extend,Function.update_self];rfl,?_⟩
    intro v rd
    obtain rfl := Option.some.inj (rd.symm.trans add.back)
    exact ok
  · have ne : j≠r := fun eq => vacant.new (eq ▸ mem)
    obtain ⟨v,rd,_⟩ := (joint.fleet.slots _ mem).ports
    rw [Enrol.extend,Function.update_of_ne ne]
    refine ⟨(old _ mem).1,?_⟩
    intro p read
    obtain rfl := Option.some.inj (read.symm.trans ((add.same _ (Finmap.mem_of_lookup_eq_some rd) ne).trans rd))
    exact (old _ mem).2 _ rd

end DCH.Primal.Physical.ChartIndex.Buckets.PairPage
