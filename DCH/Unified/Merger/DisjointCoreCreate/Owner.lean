module
public import DCH.Unified.Merger.DisjointCoreCreate.Partner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Filter
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Name)
namespace Bridge

/-- The two bounds on an owner site use the opposite supporting edges. -/
structure OwnerAt (x : Data) (s : SiteData) (o : OwnerRec) : Prop where
  owner : s.owner = some o
  side : s.polarity = o.left.side
  empty : s.inner = []
  lines : ∃ l r, s.lo.line = some l ∧ s.hi.line = some r ∧
    s.lo.kind = .equality ∧ s.hi.kind = .equality ∧
    s.lo.vertex = o.leftSrc ∧ s.hi.vertex = o.rightSrc ∧
    l.b = o.rightSrc ∧ r.a = o.leftSrc ∧
    Partner x o.left o.right o.leftSrc r.b l.a o.rightSrc

variable {x : Data} {s : SiteData} {o : OwnerRec} {I J : Inputs} {t : Params}

theorem OwnerAt.correct (h : OwnerAt x s o) (z : Projection x I J t) :
    o.canonical t J ∧ atCrossing t J s.polarity s o := by
  obtain ⟨l,r,lo,hi,kl,kh,a,b,lb,ra,p⟩ := h.lines
  have side := (mixed_mem p.mixed).2.2
  obtain ⟨ev,i,j,eq,ia,iu,jv,jb,left,right⟩ := p.spec z
  refine ⟨⟨side,ev⟩,?_⟩
  rw [h.side,atCrossing,← side]
  refine ⟨h.empty,rfl,a,b,i,j,eq,?_,?_,left,right⟩
  · refine ⟨kl,by rw [a,ia];rfl,l,lo,?_,?_⟩
    · rw [lb,← jb,← jv];exact j.edge
    rw [eq,lb,← jb,← jv];exact j.along
  refine ⟨kh,by rw [b,jb];rfl,r,hi,?_,?_⟩
  · rw [ra,← ia,← iu];exact i.edge
  rw [← eq,ra,← ia,← iu];exact i.along

theorem OwnerAt.members (h : OwnerAt x s o) (inc : x.hull ⊆ x.all) :
    o.left ∈ x.all ∧ o.right ∈ x.all ∧ o.leftSrc ∈ x.all ∧ o.rightSrc ∈ x.all := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p⟩ := h.lines
  obtain ⟨l,r,_⟩ := mixed_mem p.mixed
  exact ⟨inc l,inc r,inAll p.left.mem.1,inAll p.right.mem.2⟩

theorem OwnerAt.eventually {d : Directory} {f h : Heap} {n : Name} {w : Store R_core 10}
    (rep : Merged d I f w x n h) (a : OwnerAt x s o) :
    ∀ᶠ t in levels, let J := painted t I ∅
      o.canonical t J ∧ atCrossing t J s.polarity s o :=
  (projection rep).mono (fun _ z => a.correct z)

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
