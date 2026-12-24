module

public import DCH.Merger.ReestablishFrame
import Mathlib.Tactic

/-! The two outer guard faces protect the entire old prefix and suffix.
Their selected origins lie outside the edit and their exits can touch
an anchor. Each of those records can therefore be framed directly. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "C" => PointCertificate S V G

theorem guard_faces {Q : Finset C} {X : Finset (EdgeEquality S V G)} {p q : Old} (hp : p∈ends Q X) (hq : q∈ends Q X)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (before : p.point.1≤q.point.1) :
    p.toRight.1≤q.toRight.1 ∧ p.toLeft.1≤q.toLeft.1 := by
  cases p with
  | equality e =>
    cases q with
    | equality f => exact ⟨before,before⟩
    | selected c => exact ⟨before.trans c.origin_mem.2,after_contact e (.selected c) before⟩
  | selected c =>
    cases q with
    | equality e => exact ⟨before_contact (.selected c) e before,c.origin_mem.1.trans before⟩
    | selected d =>
      by_cases same : c=d
      · subst d; exact ⟨le_rfl,le_rfl⟩
      have disj := Set.disjoint_left.mp (apart (selected_mem hp) (selected_mem hq) same)
      have gap : c.right.1<d.left.1 := by
        by_contra! h
        let t := max c.left.1 d.left.1
        exact disj (a:=t) ⟨le_max_left ..,max_le (c.origin_mem.1.trans c.origin_mem.2) h⟩
          ⟨le_max_right ..,max_le ((c.origin_mem.1.trans before).trans d.origin_mem.2) (d.origin_mem.1.trans d.origin_mem.2)⟩
      exact ⟨gap.le.trans (d.origin_mem.1.trans d.origin_mem.2),(c.origin_mem.1.trans c.origin_mem.2).trans gap.le⟩

private theorem distinct_anchor {z : Point} (vertex : z∈upperVertices V) (gp : GeneralPosition (S∪V : Finset Point))
    (dis : Disjoint S V) (p : C) : p.origin.1≠z.1 := by
  have a := upperVertices_subset _ p.rays.vertex
  have b := upperVertices_subset _ vertex
  intro eq
  have same := gp.columns (show p.origin∈(S∪V : Finset Point) from Finset.mem_union_left _ a)
    (show z∈(S∪V : Finset Point) from Finset.mem_union_right _ b) eq
  exact Finset.disjoint_left.mp dis a (same ▸ b)

theorem stable_before {v : SpliceView} (edit : v.Valid V T) {l : Point} (left : v.leftEnd=some l)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) (p : Old) (bound : p.toRight.1≤l.1) : StableEnd v p := by
  have off (x) (h : x≤l.1) : ¬v.InEdit x := fun m => h.not_gt (m.1 l left)
  cases p with
  | equality e => exact off _ bound
  | selected c =>
    have anchor := (edit.anchor_present (.inl left)).1
    have lt := lt_of_le_of_ne (c.origin_mem.2.trans bound) (distinct_anchor anchor gp dis c)
    exact ⟨.inl ⟨l,left,lt⟩,off _ (c.origin_mem.1.trans lt.le),off _ bound⟩

theorem stable_after {v : SpliceView} (edit : v.Valid V T) {r : Point} (right : v.rightEnd=some r)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) (p : Old) (bound : r.1≤p.toLeft.1) : StableEnd v p := by
  have off (x) (h : r.1≤x) : ¬v.InEdit x := fun m => h.not_gt (m.2 r right)
  cases p with
  | equality e => exact off _ bound
  | selected c =>
    have anchor := (edit.anchor_present (.inr right)).1
    have lt := lt_of_le_of_ne (bound.trans c.origin_mem.1) (distinct_anchor anchor gp dis c).symm
    exact ⟨.inr ⟨r,right,lt⟩,off _ bound,off _ (lt.le.trans c.origin_mem.2)⟩

theorem Sites.Local.stable_wings {a b p q : Old} {all : Sites table a b} (s : all.Local p q)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (apart : (all.certs : Set C).PairwiseDisjoint PointCertificate.interval) :
    (p.toRight.1≤l.1 → ∀ z∈a::s.before.records, StableEnd v z) ∧
      (r.1≤q.toLeft.1 → ∀ z∈q::s.after.records, StableEnd v z) := by
  have front (u : Old) (mem : u∈a::s.before.records) : u∈ends all.certs all.equalities := by
    apply (all.index u).mpr
    rw [s.same,Sites.append_records]
    exact (List.mem_cons.mp mem).elim (fun eq => List.mem_cons.mpr (.inl eq)) (fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have back (u : Old) (mem : u∈q::s.after.records) : u∈ends all.certs all.equalities := by
    apply (all.index u).mpr
    rw [s.same,Sites.append_records,Sites.append_records]
    rcases List.mem_cons.mp mem with eq₀|h
    · rcases List.mem_cons.mp s.live.last_record with eq₁|h
      · rcases List.mem_cons.mp s.before.last_record with eq₂|h
        · exact List.mem_cons.mpr (.inl (eq₀.trans (eq₁.trans eq₂)))
        · have ins := List.mem_append_left (s.live.records++s.after.records) h
          exact List.mem_cons_of_mem _ ((congrArg (·∈s.before.records++(s.live.records++s.after.records)) (eq₀.trans eq₁)).mpr ins)
      · have ins := List.mem_append_right s.before.records (List.mem_append_left s.after.records h)
        exact List.mem_cons_of_mem _ ((congrArg (·∈s.before.records++(s.live.records++s.after.records)) eq₀).mpr ins)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h))
  constructor
  · intro bound z mem
    have before : z.point.1≤p.point.1 := (List.mem_cons.mp mem).elim (fun eq => (congrArg (fun z : Old => z.point.1) eq).le.trans s.before.order) (fun h => (s.before.record_range _ h).2)
    exact stable_before edit left gp dis z ((guard_faces (front _ mem) (front _ s.before.last_record) apart before).1.trans bound)
  · intro bound z mem
    have after : q.point.1≤z.point.1 := (List.mem_cons.mp mem).elim (fun eq => (congrArg (fun z : Old => z.point.1) eq).symm.le) (fun h => (s.after.record_range _ h).1.le)
    exact stable_after edit right gp dis z (bound.trans (guard_faces (back _ List.mem_cons_self) (back _ mem) apart after).2)

end DCH.Merger.Historical
