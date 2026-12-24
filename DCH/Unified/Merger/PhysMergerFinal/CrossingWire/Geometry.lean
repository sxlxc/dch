module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Jobs

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open PerturbCmp
open scoped Classical

def Edges.lowerEnds (q : Edges) := if q.east then (q.a,q.b) else (q.c,q.d)
def Edges.upperEnds (q : Edges) := if q.east then (q.c,q.d) else (q.a,q.b)

/-- The retained crossing geometry supplies the common crossing and ordered
roof edges. The search supplies the two final contact locators. -/
structure Geometry (q : Edges) (t : Params) (J : Inputs) (l r : Loc) : Prop where
  side : l.side = q.source.side
  crossing : ∃ (e : EdgeEquality (J.side l.side).toFinset (J.side (!l.side)).toFinset ∅)
      (f : EdgeEquality (J.side (!l.side)).toFinset (J.side l.side).toFinset ∅),
    e.point = f.point ∧
    q.source.eval t = e.l ∧ q.target.eval t = f.r ∧
    (q.lowerEnds.1.eval t,q.lowerEnds.2.eval t) = (f.l,f.r) ∧
    (q.upperEnds.1.eval t,q.upperEnds.2.eval t) = (e.l,e.r) ∧
    (l.eval t).1 < e.point.1 ∧ e.point.1 < (r.eval t).1

theorem Edges.crossing {q : Edges} {t : Params} {J : Inputs} {l r : Loc}
    (a : Geometry q t J l r) (i k : ℕ) :
    atCrossing t J l.side (q.site i) ⟨k,l,r,q.source,q.target⟩ := by
  obtain ⟨e,f,same,src,dst,lower,upper,left,right⟩ := a.crossing
  have lo := Prod.mk.inj lower
  have hi := Prod.mk.inj upper
  refine ⟨rfl,rfl,rfl,rfl,e,f,same,?_,?_,left,right⟩
  · refine ⟨rfl,src,_,rfl,?_,?_⟩
    · cases b : q.east <;> simp only [Edges.lowerEnds,b,Bool.false_eq_true,ite_false,ite_true] at lo
      all_goals simpa [Edges.site,b,lo.1,lo.2] using f.edge
    · rw [same]
      cases b : q.east <;> simp only [Edges.lowerEnds,b,Bool.false_eq_true,ite_false,ite_true] at lo
      all_goals simpa [Edges.site,b,lo.1,lo.2] using f.along
  · refine ⟨rfl,dst,_,rfl,?_,?_⟩
    · cases b : q.east <;> simp only [Edges.upperEnds,b,Bool.false_eq_true,ite_false,ite_true] at hi
      all_goals simpa [Edges.site,b,hi.1,hi.2] using e.edge
    · rw [← same]
      cases b : q.east <;> simp only [Edges.upperEnds,b,Bool.false_eq_true,ite_false,ite_true] at hi
      all_goals simpa [Edges.site,b,hi.1,hi.2] using e.along

theorem Geometry.assigned {x : Data} {p : Item} (job : JobSpec x p)
    {t : Params} {J : Inputs} (a : Geometry p.edges t J job.left job.right) (w : Word) (i : ℕ) :
    atCrossing t J p.site.polarity (p.site.assign ((job.job w).owner i)) ((job.job w).owner i) := by
  have side : p.site.polarity = job.left.side := a.side.symm
  rw [side]
  exact Edges.crossing a p.base i

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
