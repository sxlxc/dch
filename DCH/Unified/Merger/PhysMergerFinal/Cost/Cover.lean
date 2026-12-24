module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Leg
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open DCH.Merger DCH.Merger.Physical.BridgeCode
open BypassTable Overlay Set
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096


namespace Leg
variable {S T U : Finset Point} {c : Leg} {p lo hi q : Point} {v : SpliceView}

def Limits (S : Finset Point) (p lo hi : Point) :=
  ∀ {u : Point}, u ∈ upperVertices S → u ≠ p →
    (p.1 ≤ u.1 → p.1 ≤ hi.1 ∧ hi.1 ≤ u.1) ∧
    (u.1 ≤ p.1 → u.1 ≤ lo.1 ∧ lo.1 ≤ p.1)

theorem limits (ok : v.Valid S U) (l : v.leftEnd = some lo) (r : v.rightEnd = some hi) :
    Limits S v.old lo hi := by
  intro u hu ne
  have a := ok.old_left_link l
  have b := ok.old_right_link r
  have nx : u.1 ≠ v.old.1 := fun eq => ne (upperVertex_x_injective hu a.2.1 eq)
  exact ⟨fun h => ⟨b.2.2.1.le,ok.right_target_covers r hu (h.lt_of_ne nx.symm)⟩,
         fun h => ⟨ok.left_target_covers l hu (h.lt_of_ne nx),a.2.2.1.le⟩⟩

theorem Good.cover (a : Good S T c)
    (old : p ∈ upperVertices (S ∪ T : Finset Point))
    (gp : GeneralPosition (S ∪ T : Finset Point)) (own : q ∈ upperVertices S)
    (out : q ∉ upperClosure T) (span : q.1 ∈ Ioo c.edge.1.1 c.edge.2.1)
    (ends : c.dst = p → Limits S p lo hi ∧ lo ∈ S ∧ hi ∈ S) :
    q = lo ∨ q = hi ∨ c.active p lo hi ∧
      (q = c.source ∨ q = c.target p lo hi ∨ IncidentSeed.strict (c.pair p lo hi) q) := by
  have neq : q ≠ p := by
    rintro rfl
    exact span.2.not_ge (a.adjacent.2.2.2 _ old span.1)
  have inj {u : Point} (m : u ∈ S) (eq : q.1 = u.1) : q = u :=
    gp.columns (Finset.mem_union_left _ (upperVertices_subset _ own)) (Finset.mem_union_left _ m) eq
  by_cases first : q = lo
  · exact .inl first
  by_cases second : q = hi
  · exact .inr (.inl second)
  apply Or.inr
  apply Or.inr
  have adj := a.adjacent
  rcases c with ⟨dir,⟨l,r⟩,src⟩
  cases dir
  · change q.1 ∈ Ioo l.1 r.1 at span
    obtain ⟨m,n,e,b,event⟩ := a
    have loc : q.1 ≤ src.1 := ((event.covers e m n ⟨span.1.le,span.2.le⟩).1 own out).2
    have srcm := (event.sources e m n).1
    have live : src ≠ p := by
      rintro rfl
      have lr := adj.2.2.2 _ old (span.1.trans_le loc)
      exact lr.not_gt ((event.sources e m n).2.2.2.1.trans_le (event.sources e m n).2.2.2.2.1)
    have left : (if l = p then hi else l).1 < q.1 := by
      split
      next eq =>
        have fit := ends eq
        exact ((fit.1 own neq).1 (eq ▸ span.1.le)).2.lt_of_ne (fun h => second (inj fit.2.2 h.symm))
      exact span.1
    have away := left.trans_le loc
    refine ⟨⟨live,fun eq => away.ne (congrArg Prod.fst eq.symm)⟩,?_⟩
    rcases loc.eq_or_lt with eq | lt
    · exact .inl (upperVertex_x_injective own srcm eq)
    exact .inr (.inr (by
      change q.1 ∈ Ioo (min src.1 (if l = p then hi else l).1) (max src.1 (if l = p then hi else l).1)
      rw [min_eq_right away.le,max_eq_left away.le]; exact ⟨left,lt⟩))
  change q.1 ∈ Ioo l.1 r.1 at span
  obtain ⟨m,n,e,b,event⟩ := a
  have loc : src.1 ≤ q.1 := ((event.covers e m n ⟨span.1.le,span.2.le⟩).2 own out).1
  have srcm := (event.sources e m n).2.1
  have live : src ≠ p := by
    rintro rfl
    have lr := adj.2.2.2 _ old ((event.sources e m n).2.2.1.trans_lt (event.sources e m n).2.2.2.1)
    exact lr.not_gt (loc.trans_lt span.2)
  have right : q.1 < (if r = p then lo else r).1 := by
    split
    next eq =>
      have fit := ends eq
      exact ((fit.1 own neq).2 (eq ▸ span.2.le)).1.lt_of_ne (fun h => first (inj fit.2.1 h))
    exact span.2
  have away := loc.trans_lt right
  refine ⟨⟨live,fun eq => away.ne (congrArg Prod.fst eq)⟩,?_⟩
  rcases loc.eq_or_lt with eq | lt
  · exact .inl (upperVertex_x_injective own srcm eq.symm)
  exact .inr (.inr (by
    change q.1 ∈ Ioo (min src.1 (if r = p then lo else r).1) (max src.1 (if r = p then lo else r).1)
    rw [min_eq_left away.le,max_eq_right away.le]; exact ⟨lt,right⟩))

end Leg

end DCH.Unified.Merger.PhysMergerFinal.Cost
