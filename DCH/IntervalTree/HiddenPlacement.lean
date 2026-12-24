module

public import DCH.IntervalTree.CatalogReports
public import DCH.IntervalTree.WitnessTrace
import Mathlib.Tactic

/-! Hidden-line witness certificates survive physical endpoint insertions
and edits of other line records. A hidden survivor keeps its address with
a larger span, or disappears when its old heap is cleaned or split. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Parametric Cslib.Algorithms.Lean Sentinels Set
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def Mutable.span (s : Mutable H) (i : ℕ) : Set ℝ :=
  (s.db.links.actual.owner i).elim ∅ (fun u => finite ⁻¹' (s.extents u).span)

def Mutable.Preserves (s t : Mutable H) (i : ℕ) := t.db.links.actual.owner i≠none →
  s.db.links.actual.owner i≠none ∧ s.span i ⊆ t.span i

theorem Mutable.Preserves.trans {s t v : Mutable H} {i} (a : s.Preserves t i) (b : t.Preserves v i) :
    s.Preserves v i := fun held => let x := b held; ⟨(a x.1).1,(a x.1).2.trans x.2⟩

theorem hidden_insert {g active} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H)
    (v : Sound hp point g active s) (i : ℕ) (hidden : s.db.links.canonical.owner i=none) (x : ℝ) :
    s.Preserves (insertKey hp g point s x).ret i := by
  let out := (insertKey hp g point s x).ret
  let z := (Addressed.add g x s.endpoints).ret
  have metaInfo := Addressed.putExtent_ok hg x s.endpoints v.tree s.extents v.fields
  have ⟨_,_,rule⟩ := BucketMemory.splits_ok hp point s.bounds s.db v.store z.2
  have same : out.db=(BucketMemory.splits hp point s.bounds s.db z.2).ret := by simp [out,insertKey,metaInfo.1,z]
  have root : out.endpoints=z.1 := by simp [out,insertKey,z,metaInfo.1]
  intro held
  change out.db.links.actual.owner i≠none at held
  have eq := rule i; rw [←same] at eq
  by_cases touched : BucketMemory.touched z.2 (s.db.links.actual.owner i)
  · rw [ite_eq_left touched] at eq
    exact (held (eq.trans (by simp [BucketMemory.finalHome,hidden]))).elim
  · rw [ite_eq_right touched] at eq
    obtain ⟨u,inOut⟩ := Option.ne_none_iff_exists'.mp held
    have inOld := eq.symm.trans inOut
    obtain ⟨site,was,addr⟩ := v.pointers i u inOld
    have off : site.addr ∉ z.2.map Addressed.Event.old := fun mem => touched ⟨_,mem,addr ▸ inOld⟩
    obtain ⟨after,present,atU,_,growth⟩ := Addressed.update_span hg s.endpoints v.tree x site was off
    have a := v.fields site was; rw [addr] at a
    have field : out.extents after.addr=after := metaInfo.2.1 after (by rw [metaInfo.1]; exact present)
    rw [atU,addr] at field
    exact ⟨inOld ▸ by simp,by
      change s.span i ⊆ out.span i
      simp only [Mutable.span,inOld,inOut,Option.elim_some,a,field]; exact preimage_mono growth⟩

theorem hidden_write {g active} (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H) (v : Sound hp point g active s)
    (i j : ℕ) (fresh : ∀ k, s.db.links.actual.owner k≠none → point k=point i → k=i)
    (dest : Option Target) (other : j≠i) (hidden : s.db.links.canonical.owner j=none) :
    s.Preserves (write hp point s i dest).ret j := by
  let d := dest.map Target.placement
  let out := (write hp point s i dest).ret
  let mid := (BucketMemory.revise hp point s.extents s.db i d).ret
  obtain ⟨_,_,_,_,rule⟩ := BucketMemory.changeLine_ok hp point s.extents s.db v.store v.distinct i fresh d v.dense
  obtain ⟨_,_,home,actual⟩ := BucketMemory.revise_ok hp point s.extents s.db v.store v.distinct i fresh d
  have stored : mid.links.actual.owner j=s.db.links.actual.owner j := (congrFun actual j).trans (Function.update_of_ne other ..)
  have inactive : mid.links.canonical.owner j=none := (congrFun home j).trans ((Function.update_of_ne other ..).trans hidden)
  intro kept
  have after := rule j
  change out.db.links.actual.owner j = if _ then mid.links.canonical.owner j else mid.links.actual.owner j at after
  split_ifs at after
  next => exact (kept (after.trans inactive)).elim
  next =>
    have eq := after.trans stored
    refine ⟨fun no => kept (eq.trans no),?_⟩
    change s.span j ⊆ out.span j; unfold Mutable.span; rw [eq]; exact Subset.rfl

theorem forced_iff {S : Finset Point} {H : Type} (s : Mutable H) (i : ℕ) (r : Payload)
    (valid : r.Good S) (a : Arc) (present : a ∈ r.arcs) (u : ℕ) :
    BucketMemory.forced s.extents (s.db.links.actual.owner i) (some ⟨u,a.lo,a.hi⟩) ↔
      s.db.links.actual.owner i≠none ∧ ¬Envelope.activity S a.point ⊆ s.span i := by
  have ⟨_,pos,_,act⟩ := valid.arcs_ok a present
  let I : Range := ⟨a.lo,a.hi,pos.le⟩
  have eq : Envelope.activity S a.point=I.points := by ext x; exact act x
  cases addr : s.db.links.actual.owner i with
  | none => simp [BucketMemory.forced]
  | some k =>
    have fit := fits_iff (s.extents k) I pos
    simp [BucketMemory.forced,Mutable.span,addr,eq,←fit,I]

end DCH.IntervalTree.Maintenance
