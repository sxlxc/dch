module

public import DCH.IntervalTree.MutableState
public import DCH.IntervalTree.LineRepair
public import DCH.IntervalTree.ArcReport
import Mathlib.Tactic

/-! One shared LCA lookup per streamed chunk, followed by handle edits,
lazy placements and density-triggered rebuilds. The representation
invariant also applies to a partially installed report. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Parametric Cslib.Algorithms.Lean Set Sentinels
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def Mutable.Pointers (s : Mutable H) :=
  ∀ i u, s.db.links.actual.owner i=some u → ∃ z ∈ s.endpoints.root.sites, z.addr=u

structure Sound (hp : VerticalHeap H D) (point : ℕ → Point) (g : ℕ) (active : ℕ → Set ℝ) (s : Mutable H) : Prop where
  tree : s.endpoints.Valid g
  fields : s.Valid
  pointers : s.Pointers
  store : BucketMemory.Valid hp point s.db
  distinct : BucketMemory.Distinct point s.db
  homes : s.toState.Canonical
  dense : ∀ k, ¬s.db.links.dirty k
  cover : s.toState.Covers active

structure Target where
  chunk : ℝ × ℝ
  placement : BucketMemory.Placement

def Target.Good (s : Mutable H) (t : Target) :=
  t.chunk.1≤encode t.placement.lo ∧ encode t.placement.lo≤encode t.placement.hi ∧ encode t.placement.hi≤t.chunk.2 ∧
  s.endpoints.root.Owns t.chunk.1 t.chunk.2 t.placement.node

def activityOf : Option Target → Set ℝ
  | none => ∅
  | some t => Icc (encode t.placement.lo) (encode t.placement.hi)

def write (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H) (i : ℕ) (target : Option Target) : TimeM ℕ (Mutable H) :=
  let changed := BucketMemory.changeLine hp point s.extents s.db i (target.map Target.placement)
  ⟨{s with db := changed.ret,bounds := fun j => if j=i then target.elim (0,0) Target.chunk else s.bounds j},changed.time+2⟩

theorem write_sound {g active} (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H) (v : Sound hp point g active s)
    (i : ℕ) (fresh : ∀ j, s.db.links.actual.owner j≠none → point j=point i → j=i) (dest : Option Target)
    (valid : ∀ z, dest=some z → z.Good s) :
    let out := (write hp point s i dest).ret
    Sound hp point g (Function.update active i (activityOf dest)) out := by
  let d := dest.map Target.placement
  let out := (write hp point s i dest).ret
  let mid := (BucketMemory.revise hp point s.extents s.db i d).ret
  have ⟨new,disj,canon,density,rule⟩ := BucketMemory.changeLine_ok hp point s.extents s.db v.store v.distinct i fresh d v.dense
  change out.db.links.canonical.owner=_ at canon
  have ⟨_,_,mh,ma⟩ := BucketMemory.revise_ok hp point s.extents s.db v.store v.distinct i fresh d
  change mid.links.actual.owner=_ at ma
  change mid.links.canonical.owner=_ at mh
  have both (z) (eq : dest=some z) : ∃ a ∈ s.endpoints.root.sites, a.addr=z.placement.node ∧ Icc z.chunk.1 z.chunk.2 ⊆ a.span := by
    obtain ⟨l,ord,r,home⟩ := valid z eq
    exact owner_site v.tree.1 (l.trans (ord.trans r)) home
  have fromHome : out.toState.Canonical := by
    intro j u home; change out.db.links.canonical.owner j=some u at home; rw [canon] at home
    by_cases eq : j=i
    · subst j; rw [Function.update_self] at home
      cases target : dest with
      | none => simp [d,target] at home
      | some z =>
        have atU : z.placement.node=u := by simpa [d,target] using home
        have ⟨lo,ord,hi,geo⟩ := valid _ target
        simpa [out,write,target,atU] using And.intro (lo.trans (ord.trans hi)) geo
    · rw [Function.update_of_ne eq] at home; simpa [out,write,eq] using v.homes j u home
  have ptr (j u) (home : mid.links.canonical.owner j=some u) : ∃ z ∈ s.endpoints.root.sites, z.addr=u := by
    have atU := fromHome j u (by rwa [canon,←mh])
    obtain ⟨z,hz,addr,_⟩ := owner_site v.tree.1 atU.1 atU.2; exact ⟨z,hz,addr⟩
  have previous (j u) (kept : mid.links.actual.owner j=some u) : ∃ z ∈ s.endpoints.root.sites, z.addr=u := by
    rw [ma] at kept
    by_cases eq : j=i
    · subst j; rw [Function.update_self] at kept
      by_cases saved : s.db.links.actual.owner i=some u
      · exact v.pointers i u saved
      · have tag := BucketMemory.final_fresh s.extents _ d u kept saved
        exact ptr i u (by rw [mh,Function.update_self]; exact tag)
    · rw [Function.update_of_ne eq] at kept; exact v.pointers j u kept
  have acted (j) : out.db.links.actual.owner j=mid.links.actual.owner j ∨ out.db.links.actual.owner j=mid.links.canonical.owner j := by
    rw [show out.db.links.actual.owner j=_ from rule j]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have pointers : out.Pointers := by
    intro j u home; rcases acted j with orig|cleaned
    · exact previous j u (orig.symm.trans home)
    · exact ptr j u (cleaned.symm.trans home)
  refine ⟨v.tree,v.fields,pointers,new,disj,fromHome,density,?_⟩
  intro j occupied
  let newActivity := Function.update active i (activityOf dest)
  have geometrical : (∃ u, out.db.links.canonical.owner j=some u) ∧ newActivity j ⊆ Icc (out.bounds j).1 (out.bounds j).2 := by
    by_cases eq : j=i
    · subst j; cases target : dest with
      | none => simp [target,activityOf] at occupied
      | some z =>
        have ⟨l,_,r,_⟩ := valid z target
        exact ⟨⟨z.placement.node,by rw [canon]; simp [d,target]⟩,by simpa [newActivity,out,write,target,activityOf] using Icc_subset_Icc l r⟩
    · have ⟨⟨u,hu⟩,fit,_⟩ := v.cover j (by simpa [eq] using occupied)
      exact ⟨⟨u,by rw [canon,Function.update_of_ne eq]; exact hu⟩,by simpa [newActivity,out,write,eq] using fit⟩
  refine ⟨geometrical.1,geometrical.2,?_⟩
  rcases acted j with untouched|reinstalled
  · by_cases eq : j=i
    · subst j; cases target : dest with
      | none => simp [target,activityOf] at occupied
      | some z =>
        obtain ⟨site,present,addr,fit⟩ := both z target
        have writeSpan := v.fields site present
        rw [addr] at writeSpan
        have ⟨l,_,r,_⟩ := valid z target
        have allowed : fits (s.extents z.placement.node) z.placement.lo z.placement.hi := by
          rw [writeSpan]; exact ⟨(fit ⟨le_rfl,l.trans ((valid z target).2.1.trans r)⟩).1.trans l,r.trans (fit ⟨l.trans ((valid z target).2.1.trans r),le_rfl⟩).2⟩
        have ⟨u,held,fit'⟩ := BucketMemory.placement_fits s.extents (s.db.links.actual.owner i) z.placement allowed
        have atU : out.db.links.actual.owner i=some u := by rw [untouched,ma,Function.update_self]; simpa [d,target] using held
        obtain ⟨a,ha,eq⟩ := pointers i u atU
        have field := v.fields a ha; rw [eq] at field
        exact ⟨a,ha,by simpa [out,target,eq] using atU,by simpa [target,activityOf,←field,Addressed.Site.span] using Icc_subset_Icc fit'.1 fit'.2⟩
    · obtain ⟨_,_,z,was,held,wide⟩ := v.cover j (by simpa [eq] using occupied)
      exact ⟨z,was,by rw [show out.db.links.actual.owner j=_ from untouched,ma,Function.update_of_ne eq]; exact held,
        by simpa [eq] using wide⟩
  · obtain ⟨u,atU⟩ := geometrical.1
    have geo := fromHome j u atU
    obtain ⟨z,seen,addr,fit⟩ := owner_site v.tree.1 geo.1 geo.2
    have actual : out.db.links.actual.owner j=some u := reinstalled.trans ((congrFun (mh.trans canon.symm) j).trans atU)
    exact ⟨z,seen,addr ▸ actual,geometrical.2.trans fit⟩

end DCH.IntervalTree.Maintenance
