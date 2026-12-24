module

public import DCH.Merger.ReestablishConsumedSelections
public import DCH.Merger.StreakPartition
import Mathlib.Tactic

/-! The endpoint order encoded by both saved archives implies the
pairwise disjointness of all their selected ray intervals. An actual
equality separates selections from different negative streaks. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex
open scoped Classical
variable {S T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "End" => SiteEnd S T G
local notation "Rev" => SiteEnd T S K

theorem SiteEnd.Ordered.through {a b c : End} (h : a.Ordered b) (k : b.Ordered c) : a.Ordered c := by
  refine ⟨h.1.trans k.1,?_⟩
  cases a with
  | equality => trivial
  | selected p =>
    cases c with
    | equality => trivial
    | selected q =>
      cases b with
      | selected m => exact h.2.trans ((m.origin_mem.1.trans m.origin_mem.2).trans_lt k.2)
      | equality e =>
        have dis := p.separated_by_equality q e.inner e.facing h.1 k.1
        by_contra! no
        have pri := p.origin_mem
        have post := q.origin_mem
        have w := h.1.trans k.1
        change p.origin.1<q.origin.1 at w
        change q.left.1≤p.right.1 at no
        have hl : max p.left.1 q.left.1∈p.interval := ⟨le_max_left ..,max_le (pri.1.trans pri.2) no⟩
        have hr : max p.left.1 q.left.1∈q.interval := ⟨le_max_right ..,max_le (pri.1.trans (w.le.trans post.2)) (post.1.trans post.2)⟩
        exact Set.disjoint_left.mp dis hl hr

private theorem prepend_ordered {a b : End} {rest : List End} (h : a.Ordered b) (more : (b::rest).Pairwise SiteEnd.Ordered) :
    (a::b::rest).Pairwise SiteEnd.Ordered := by
  apply List.Pairwise.cons _ more
  intro z mem
  rcases List.mem_cons.mp mem with rfl|tail
  · exact h
  · exact h.through ((List.pairwise_cons.mp more).1 z tail)

private theorem compare_order {ends : List End} (inc : ends.Pairwise SiteEnd.Ordered) {a b : End} (ha : a∈ends) (hb : b∈ends) (diff : a≠b) : a.Ordered b ∨ b.Ordered a := by
  induction ends with
  | nil => cases ha
  | cons z tail ih =>
    obtain ⟨first,last⟩ := List.pairwise_cons.mp inc
    rcases List.mem_cons.mp ha with rfl|later
    · exact .inl (first b ((List.mem_cons.mp hb).resolve_left diff.symm))
    rcases List.mem_cons.mp hb with rfl|after
    · exact .inr (first a later)
    · exact ih last later after

private theorem extents_apart {c d : PointCertificate S T G} (sep : (SiteEnd.selected c).Ordered (.selected d)) : Disjoint c.interval d.interval :=
  Set.disjoint_left.mpr (fun _ p q => sep.2.not_ge (q.1.trans p.2))

private theorem list_apart {ends : List End} (sorted : ends.Pairwise SiteEnd.Ordered) {c d : PointCertificate S T G}
    (hc : .selected c∈ends) (hd : .selected d∈ends) (diff : c≠d) : Disjoint c.interval d.interval := by
  rcases compare_order sorted hc hd (fun eq => diff (SiteEnd.selected.inj eq)) with less|more
  · exact extents_apart less
  · exact (extents_apart more).symm

def HeldSites.entries {a b : Rev} : HeldSites tab a b → List Rev
  | .done _ => []
  | @step _ _ _ _ _ q _ _ tail => q::tail.entries

theorem HeldSites.sorted_entries {a b : Rev} (s : HeldSites tab a b) : (a::s.entries).Pairwise SiteEnd.Ordered := by
  induction s with
  | done => exact List.pairwise_singleton _ _
  | step held _ ih => exact prepend_ordered held.order ih

theorem HeldSites.in_entries {a b : Rev} (s : HeldSites tab a b) (z : Rev) : z∈s.ends ↔ z∈a::s.entries := by
  induction s with
  | done => simp [ends,entries]
  | step _ _ ih => simp only [ends,entries,Finset.mem_insert,List.mem_cons] at ih ⊢; rw [ih]

namespace Historical

theorem Sites.sorted_entries {a b : End} (s : Sites table a b) : (a::s.records).Pairwise SiteEnd.Ordered := by
  induction s with
  | done => exact List.pairwise_singleton _ _
  | @step a b c cell tail ih =>
    apply prepend_ordered _ ih
    cases cell with
    | forward _ _ saved _ _ => exact saved.valid.2.1
    | reverse e f w _ => exact ⟨w,trivial⟩

theorem Sites.apart {a b : End} (s : Sites table a b) : (s.certs : Set (PointCertificate S T G)).PairwiseDisjoint PointCertificate.interval := by
  intro c hc d hd ne
  exact list_apart s.sorted_entries ((s.index _).mp (sel_end hc)) ((s.index _).mp (sel_end hd)) ne

theorem Sites.reverse_apart {a b : End} (s : Sites table a b) (prior : Opposite (K:=K) tab s.bands) :
    (prior.selections : Set (PointCertificate T S K)).PairwiseDisjoint PointCertificate.interval := by
  intro c hc d hd ne
  have ci := (prior.selection_iff c).mp hc
  have di := (prior.selection_iff d).mp hd
  clear hc hd
  induction s with
  | done => cases prior; cases ci
  | @step p m last cell tail ih =>
    cases cell with
    | forward => cases prior with | forward _ _ rest => exact ih rest ci di
    | reverse e f _ _ =>
      cases prior with | reverse _ _ u v eqL eqR cells rest =>
      simp only [Opposite.ends,Finset.mem_insert,reduceCtorEq,false_or,Finset.mem_union] at ci di
      have cross (i j : PointCertificate T S K) (here : SiteEnd.selected i∈cells.ends) (there : SiteEnd.selected j∈rest.ends) : Disjoint i.interval j.interval := by
        have extent := (cells.record_range _ here).2
        have after := (tail.old_reverse (tail.selected_reverseAt rest there)).1.1
        exact i.separated_by_equality j v.inner v.facing (lt_of_le_of_ne extent (v.no_vertex i.rays.vertex)) ((congrArg Prod.fst eqR).trans_lt after)
      rcases ci with left|right <;> rcases di with first|second
      · exact list_apart cells.sorted_entries ((cells.in_entries _).mp left) ((cells.in_entries _).mp first) ne
      · exact cross c d left second
      · exact (cross d c first right).symm
      · exact ih rest right second

end Historical
end DCH.Merger
