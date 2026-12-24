module
public import DCH.Unified.Merger.PhysMergerFinal.InnerMeet
import Mathlib.Tactic

/-! Fix the four query records before choosing a perturbation parameter.
The two stationary locators are determined by following the stored pointer
and its neighbor. Equality of their cache addresses suffices. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {x data : Data} {side high : Bool} {heap : Heap} {z : SiteData}
  {l r l' r' : Loc} {line line' : Line}

private theorem CrossingRows.west (a : CrossingRows x data side heap z high l r line) :
    Access.Facing heap true r (some l) := by
  obtain ⟨_,lk,p,_⟩ := a.prev
  refine ⟨a.right,⟨_,lk,p⟩,?_⟩
  intro v m
  obtain rfl := Option.mem_some_iff.mp m
  obtain ⟨_,rd,_,c⟩ := a.next
  exact ⟨a.left,_,rd,c⟩

private theorem CrossingRows.east (a : CrossingRows x data side heap z high l r line) :
    Access.Facing heap false l (some r) := by
  obtain ⟨_,lk,p,_⟩ := a.next
  refine ⟨a.left,⟨_,lk,p⟩,?_⟩
  intro v m
  obtain rfl := Option.mem_some_iff.mp m
  obtain ⟨_,rd,_,c⟩ := a.prev
  exact ⟨a.right,_,rd,c⟩

theorem CrossingRows.evals (a : CrossingRows x data side heap z high l r line)
    (b : CrossingRows x data side heap z high l' r' line') (τ : Params) :
    l.eval τ = l'.eval τ ∧ r.eval τ = r'.eval τ ∧ line = line' := by
  have eq := a.vertex.symm.trans b.vertex
  have same := Option.some.inj (a.ref.symm.trans b.ref)
  cases high
  · obtain ⟨right,left⟩ := Refine.facing_same (τ:=τ) a.west b.west (congrArg Loc.cache eq)
    exact ⟨left,right,same⟩
  obtain ⟨left,right⟩ := Refine.facing_same (τ:=τ) a.east b.east (congrArg Loc.cache eq)
  exact ⟨left,right,same⟩

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} (a : Enclosed w t)

include a

theorem Enclosed.fixed_crossing (mem : z ∈ stream false w.hist) (high : Bool)
    (kind : (if high then z.hi else z.lo).kind = .equality) :
    ∃ l r line, CrossingRows w.x w.data b t.heap z high l r line ∧
      ∀ᶠ τ in levels,
        let S := ((painted τ J G).side (!b)).toFinset
        let V := ((painted τ I K).side b).toFinset
        let H := w.x.family τ b
        ∀ e : EdgeEquality S V H,
          (if high then z.hi else z.lo).matches τ high (.equality e) →
            Exact.Intersection ⟨l,r,line.a,line.b⟩ τ e.point := by
  obtain ⟨τ,ready,cross⟩ := (w.ordered.and a.crossing).exists
  obtain ⟨_,_,_,_,_,_,order,_⟩ := ready
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  let start := if high then j else i
  have at_ : (if high then z.hi else z.lo).matches τ high start := by
    unfold start
    cases high
    · exact lo
    exact hi
  cases hx : start with
  | selected c => rw [hx] at at_; exact (Kind.noConfusion (kind.symm.trans at_.1))
  | equality e =>
    rw [hx] at at_
    obtain ⟨l,r,line,rows,_⟩ := cross z mem high e at_
    refine ⟨l,r,line,rows,?_⟩
    filter_upwards [a.crossing] with σ next
    intro S V H g match_
    obtain ⟨l',r',line',other,geo⟩ := next z mem high g match_
    obtain ⟨left,right,rfl⟩ := rows.evals other σ
    exact intersection_congr geo left right rfl rfl

end DCH.Unified.Merger.PhysMergerFinal.Start
