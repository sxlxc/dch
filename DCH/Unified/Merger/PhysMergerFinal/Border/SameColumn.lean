module
public import DCH.Unified.Merger.PhysMergerFinal.Border.RetagColumns
public import DCH.Merger.Machine.LostEqualityStableEdge
public import DCH.Unified.Merger.SpineCore.CrossEnds
import Mathlib.Tactic

/-! Away from the edited interval both equality edges retain their column. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineCore.Init SpineCore.Init.Axis SpineCore.Init.Cross TwoPhaseEngine
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Sequence
variable {x y : Data} {τ : Params} {I A : Inputs} {c : Columns}
  {d e f : Bool} {a b : ℝ} {z : SiteData} {us vs xs ys zs : List SiteData}
  {rows : List (Bool × SiteData)}

open PhysMergerStep Overlay Historical Exchange
variable {S T : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable S} {other : CandidateTable T} {p q : SiteEnd S T H}
  {bs : List (SiteBand S T H)} {sta edit : List SiteData}
open DisjointCoreCreate Relabel Incident
variable {links : Relabel.Links} {high : Bool} {bound_ : BoundRec}

theorem old_column {U V : Finset Point} {view : SpliceView} {l r : Point}
    (edit : view.Valid S V) (lo : view.leftEnd = some l) (hi : view.rightEnd = some r)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (gp' : GeneralPosition (V ∪ U : Finset Point)) (dis' : Disjoint V U)
    {u : SiteEnd S T H} {v : SiteEnd V U K} (a : bound_.matches τ high u) (c : bound_.matches τ high v)
    (off : u.point.1 ≤ l.1 ∨ r.1 ≤ u.point.1) :
    u.point.1 = v.point.1 := by
  have adj (i : EdgeEquality S T H) (le : i.point.1 ≤ l.1 ∨ r.1 ≤ i.point.1) :
      Adjacent (upperVertices V) i.l i.r := by
    rcases le with left | right
    · obtain ⟨t,a,b⟩ := exists_between i.column.1
      exact DCH.Merger.Physical.PaperReplace.EqualityIndex.outside_edge edit lo hi i.edge
        ⟨a,b.trans i.column.2⟩ (.inl (b.trans_le left))
    obtain ⟨t,a,b⟩ := exists_between i.column.2
    exact DCH.Merger.Physical.PaperReplace.EqualityIndex.outside_edge edit lo hi i.edge
      ⟨i.column.1.trans a,b⟩ (.inr (right.trans_lt a))
  cases u <;> cases v
  case selected.selected =>
    exact congrArg Prod.fst (a.2.1.symm.trans c.2.1)
  case selected.equality => exact (Kind.noConfusion (a.1.symm.trans c.1))
  case equality.selected => exact (Kind.noConfusion (a.1.symm.trans c.1))
  case equality.equality e f =>
    obtain ⟨_,left,l,ml,al,onl⟩ := a
    obtain ⟨_,right,r,mr,ar,onr⟩ := c
    obtain rfl := Option.some.inj ((show bound_.line = some l from ml).symm.trans mr)
    have pair : (e.l,e.r) = (f.l,f.r) := by
      by_contra ne
      have eq := left.symm.trans right
      have x := e.edge.2.2.1
      have y := f.edge.2.2.1
      rcases edges_ordered upperVertex_x_injective (adj e off) f.edge ne with p|p <;>
        cases high <;> simp at eq <;> simp only [eq] at x p <;> linarith
    have s := (Compare.equality_x gp dis e al onl).2
    rw [(Prod.mk.inj pair).1,(Prod.mk.inj pair).2] at s
    exact s.symm.trans (Compare.equality_x gp' dis' f ar onr).2



variable {B J : Inputs} {k : Columns} {view : SpliceView} {l r : Point}

theorem legal_sides (pad : TieBookWrapper.Padded I A) (d : Bool) :
    GeneralPosition (Stu A d ∪ Stu A (!d) : Finset Point) ∧
    Disjoint (Stu A d) (Stu A (!d)) := by
  cases d
  · exact ⟨pad.general,pad.apart⟩
  rw [Finset.union_comm]
  exact ⟨pad.general,pad.apart.symm⟩

theorem same_axis (old : Model τ A I x c) (now : Model τ B J y k)
    (before : z ∈ spine x) (after : site links z ∈ spine y)
    (pol : z.polarity = d)
    (eq : A.side d = B.side d ∨
      view.Valid (Stu A d) (Stu B d) ∧ view.leftEnd = some l ∧ view.rightEnd = some r ∧
      (Pin.column c high z ≤ l.1 ∨ r.1 ≤ Pin.column c high z)) :
    Pin.column k high (site links z) = Pin.column c high z := by
  obtain ⟨u,h,co⟩ := old.endpoint before pol high
  obtain ⟨v,m,cn⟩ := now.endpoint after pol high
  have key : (Incident.bound links (Pin.edge high z)).matches τ high v := by
    cases high <;> exact m
  rw [co,cn]
  obtain ⟨gp,dis⟩ := legal_sides old.pad d
  obtain ⟨gp',dis'⟩ := legal_sides now.pad d
  rcases eq with same|⟨edit,lo,hi,off⟩
  · have same' : Stu A d = Stu B d := by rw [Stu,Stu,same]
    clear co
    unfold End at u
    generalize Stu A d = U at gp dis u h same' ⊢
    subst U
    exact same_coord gp' dis' gp dis key (retag_match h)
  rw [co] at off
  exact (old_column edit lo hi gp dis gp' dis' (retag_match h) key off).symm

end Sequence

end DCH.Unified.Merger.PhysMergerFinal.Border
