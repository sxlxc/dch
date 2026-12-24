module
public import DCH.Unified.Merger.DisjointCoreFront.Probe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Filter PerturbCmp SymbolicApply
def rayLine (l : Line) : SymShortcut := ⟨l.a.point,l.b.point⟩

def CorrectSign (t : Params) (l : Line) (v : Loc) :=
  Perturb.HasSign (decidePred polyOrient ![l.a.point,l.b.point,v.point])
    (orientReal (l.a.eval t) (l.b.eval t) (v.eval t))

def Signs (t : Params) (z : SiteData) :=
  ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → ∀ v ∈ z.inner, CorrectSign t l v

theorem signs_eventually (z : SiteData) : ∀ᶠ t in levels, Signs t z := by
  let ls := (z.lo.line.toList ++ z.hi.line.toList).toFinset
  have all : ∀ᶠ t in levels, ∀ l ∈ ls, ∀ v ∈ z.inner.toFinset, CorrectSign t l v := by
    refine (eventually_all_finset _).mpr fun l _ => (eventually_all_finset _).mpr fun v _ => ?_
    filter_upwards [decidePred_sound polyOrient ![l.a.point,l.b.point,v.point]] with t ok
    simpa [CorrectSign,Loc.eval,eval_polyOrient] using ok
  filter_upwards [all] with t ok
  exact fun l hl v hv => ok l (by simpa [ls] using hl) v (List.mem_toFinset.mpr hv)

variable {S T : Finset Point} {H : Finset Shortcut} {t : Params} {z : SiteData}

/-- An oriented upper edge never reports a point of its own upper closure
as strictly above it. This includes the two endpoints of the edge. -/
theorem support_false {v : Loc} {l : Line} (ok : CorrectSign t l v)
    (edge : Adjacent (upperVertices S) (l.a.eval t) (l.b.eval t))
    (mem : v.eval t ∈ upperClosure S) :
    strictlyAbove v.point (rayLine l) = false := by
  let k : Shortcut := ⟨_,_,edge.2.2.1⟩
  have eq : (rayLine l).MatchesAt t k := ⟨rfl,rfl⟩
  rw [strictlyAbove_eq_decide_at eq ok,decide_eq_false_iff_not]
  exact (upperEdge_support edge _ mem).not_gt

end DCH.Unified.Merger.DisjointCoreTwoPhase
