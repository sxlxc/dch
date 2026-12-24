module
public import DCH.Merger.Machine.BridgeGeneralBudget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open DCH.Merger DCH.Merger.Physical.BridgeCode
open BypassTable Overlay Set
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- One of the two directed bypasses of an old mixed edge. -/
structure Leg where
  dir : Bool
  edge : Point × Point
  source : Point

namespace Leg
variable {c : Leg} {S T U : Finset Point} {p lo hi q : Point} {v : SpliceView}

def dst (c : Leg) := if c.dir then c.edge.2 else c.edge.1

def target (c : Leg) (p lo hi : Point) :=
  if c.dst = p then (if c.dir then lo else hi) else c.dst

def pair (c : Leg) (p lo hi : Point) := (c.source,c.target p lo hi)

def active (c : Leg) (p lo hi : Point) :=
  c.source ≠ p ∧ c.source ≠ c.target p lo hi

def Good (S T : Finset Point) (c : Leg) : Prop :=
  if c.dir then
    c.edge.1 ∈ T ∧ c.edge.2 ∈ S ∧ Adjacent (upperVertices (T ∪ S : Finset Point)) c.edge.1 c.edge.2 ∧
      ∃ a, BridgeEvent T S c.edge.1 c.edge.2 a c.source
  else
    c.edge.1 ∈ S ∧ c.edge.2 ∈ T ∧ Adjacent (upperVertices (S ∪ T : Finset Point)) c.edge.1 c.edge.2 ∧
      ∃ b, BridgeEvent S T c.edge.1 c.edge.2 c.source b

theorem Good.adjacent (a : Good S T c) :
    Adjacent (upperVertices (S ∪ T : Finset Point)) c.edge.1 c.edge.2 := by
  unfold Good at a
  split at a
  · exact Finset.union_comm T S ▸ a.2.2.1
  exact a.2.2.1

theorem Good.survives (a : Good S T c) : Nonempty (SurvivingArc S T c.source c.dst) := by
  unfold Good at a
  unfold dst
  split_ifs at a ⊢
  all_goals obtain ⟨l,r,e,y,ev⟩ := a
  · exact SurvivingArc.right ev e l r
  exact SurvivingArc.left ev e l r

theorem Good.edited (a : Good S T c) (view : v.Valid S U) (shrink : upperClosure U ⊆ upperClosure S)
    (dis : Disjoint U T) (old : v.old ∈ upperVertices (S ∪ T : Finset Point))
    (left : v.leftEnd = some lo) (right : v.rightEnd = some hi)
    (live : c.source ≠ v.old) : EditedArc U T c.source (c.target v.old lo hi) := by
  unfold target
  split
  next hp =>
    rcases c with ⟨dir,⟨l,r⟩,src⟩
    cases dir
    · change l = v.old at hp
      subst l
      obtain ⟨m,n,e,b,event⟩ := a
      exact EditedArc.deleted_left view shrink dis event e m n right live
    change r = v.old at hp
    subst r
    obtain ⟨m,n,e,b,event⟩ := a
    exact EditedArc.deleted_right view shrink dis event e m n left live
  next away =>
    obtain ⟨arm⟩ := a.survives
    exact EditedArc.survived view shrink old arm live away

theorem Good.span (a : Good S T c) (live : c.source ≠ p)
    (ends : c.dst = p → ∀ {u : Point}, u ∈ upperVertices S → u ≠ p →
      (p.1 ≤ u.1 → p.1 ≤ hi.1 ∧ hi.1 ≤ u.1) ∧
      (u.1 ≤ p.1 → u.1 ≤ lo.1 ∧ lo.1 ≤ p.1)) :
    IncidentSeed.inSpan (c.pair p lo hi) c.edge ∧
      (if c.dir then c.source.1 ≤ (c.target p lo hi).1 else (c.target p lo hi).1 ≤ c.source.1) := by
  rcases c with ⟨dir,⟨l,r⟩,src⟩
  cases dir
  · obtain ⟨m,n,e,b,event⟩ := a
    obtain ⟨av,_,le,ab,br,_,_⟩ := event.sources e m n
    have bound : l.1 ≤ (if l=p then hi else l).1 ∧ (if l=p then hi else l).1 ≤ src.1 := by
      split
      next h => subst l; exact (ends rfl av live).1 le
      exact ⟨le_rfl,le⟩
    have cap := ab.le.trans br
    exact ⟨⟨le_min le bound.1,max_le cap (bound.2.trans cap)⟩,bound.2⟩
  obtain ⟨m,n,e,b,event⟩ := a
  obtain ⟨_,bv,lb,ab,le,_,_⟩ := event.sources e m n
  have bound : src.1 ≤ (if r=p then lo else r).1 ∧ (if r=p then lo else r).1 ≤ r.1 := by
    split
    next h => subst r; exact (ends rfl bv live).2 le
    exact ⟨le,le_rfl⟩
  have cap := lb.trans ab.le
  exact ⟨⟨le_min cap (cap.trans bound.1),max_le le bound.2⟩,bound.1⟩

end Leg

end DCH.Unified.Merger.PhysMergerFinal.Cost
