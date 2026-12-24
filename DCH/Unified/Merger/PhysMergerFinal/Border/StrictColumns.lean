module
public import DCH.Unified.Merger.PhysMergerFinal.Border.SameColumn
import all DCH.Unified.Merger.SpineCore.GuardBounds
import all DCH.Unified.Merger.SpineCore.Exterior
import Mathlib.Tactic

/-! Only the two immediately adjoining reverse sites can acquire a moved endpoint. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical Exchange GuardIndex Set DisjointCoreWindow

variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {z : SiteData} {c : Columns}



namespace OuterColumns
variable (w : History.Guarded τ S V T H L ss us view l r own)
include w

theorem left_of_cut (i : SiteEnd V S L) (off : i.point.1 < w.faces.p.point.1) :
    i.point.1 ≤ l.1 := by
  by_contra! lt
  cases i with
  | selected u =>
    exact (off.trans w.faces.left).not_ge
      ((w.facts.valid.old_left_link w.facts.west).2.2.2 _ u.rays.vertex lt)
  | equality e =>
    obtain ⟨j,m,eq⟩ := reverse_index w e
    change l.1 < e.point.1 at lt
    rw [←eq] at lt
    exact off.not_ge ((lower w.faces.first m lt).trans_eq (congrArg Prod.fst eq))

theorem right_of_cut (i : SiteEnd V S L) (off : w.faces.q.point.1 < i.point.1) :
    r.1 ≤ i.point.1 := by
  by_contra! lt
  cases i with
  | selected u =>
    exact lt.not_ge
      ((w.facts.valid.old_right_link w.facts.east).2.2.2 _ u.rays.vertex (w.faces.right.trans off))
  | equality e =>
    obtain ⟨j,m,eq⟩ := reverse_index w e
    change e.point.1 < r.1 at lt
    rw [←eq] at lt
    exact off.not_ge ((congrArg Prod.fst eq.symm).le.trans (upper w.faces.last m lt))


omit w in
theorem buffered {x : Data} {a b : ℝ} {pre post ps qs zs : List SiteData}
    (tiles : Interval c a b zs) (lt : a < b) (ord : Ordered x c)
    (eq : spine x = pre ++ (ps ++ (zs ++ (qs ++ post)))) (m : z ∈ pre ++ post) :
    (c.hi z ≤ a ∧ (ps ≠ [] → c.hi z < a)) ∨ (b ≤ c.lo z ∧ (qs ≠ [] → b < c.lo z)) := by
  have sorted := ord.sorted
  have cut : spine x = (pre ++ ps) ++ (zs ++ (qs ++ post)) := by simpa using eq
  rw [cut] at sorted
  obtain ⟨left,tail,before⟩ := List.pairwise_append.mp sorted
  have west (v) (h : v ∈ pre ++ ps) : c.hi v ≤ a := by
    cases tiles with
    | done => exact (lt_irrefl _ lt).elim
    | step start _ => exact (before v h _ List.mem_cons_self).trans_eq start
  obtain ⟨_,right,after⟩ := List.pairwise_append.mp tail
  have east (v) (h : v ∈ qs ++ post) : b ≤ c.lo v :=
    end_le tiles lt (fun _ n => after _ n _ h)
  rcases List.mem_append.mp m with l|r
  · refine .inl ⟨west _ (List.mem_append_left _ l),fun n => ?_⟩
    obtain ⟨v,h⟩ := List.exists_mem_of_ne_nil _ n
    exact lt_of_le_of_lt ((List.pairwise_append.mp left).2.2 _ l _ h)
      ((ord.width v (by simp [cut,h])).trans_le (west v (List.mem_append_right _ h)))
  refine .inr ⟨east _ (List.mem_append_right _ r),fun n => ?_⟩
  obtain ⟨v,h⟩ := List.exists_mem_of_ne_nil _ n
  exact lt_of_le_of_lt (east v (List.mem_append_left _ h))
    ((ord.width v (by simp [cut,h])).trans_le ((List.pairwise_append.mp right).2.2 _ h _ r))

end OuterColumns

end DCH.Unified.Merger.SpineCore
