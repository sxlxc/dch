module

public import DCH.Merger.InitialCoverage
public import DCH.Merger.ExchangeRecords
import Mathlib.Tactic

/-! Each open or suspended splitter in the creation pass is the very
handle used in the first Replace. The proof reconstructs the geometric
invariant without probing or initializing any splitter a second time. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical OracleArray TreeSplitter
open scoped Classical

namespace Seeding
variable {S T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
  {p q b : SiteEnd S T G} {Q : Finset (PointCertificate S T G)}
local notation "P" => SiteEnd S T G
local notation "C" => PointCertificate S T G
local notation "X" => EdgeEquality S T G
local notation "D" => discretize T G

inductive Carries (table : CandidateTable S) :
    {p q : P} → StoredSites p q → HeldSites table p q → Prop
  | done (p : P) : Carries table (.done p) (.done p)
  | step {p q b : P} {tail : StoredSites q b} {later : HeldSites table q b}
      (arc : Archived table p q) (rest : Carries table tail later) :
      Carries table (.step arc.cell tail) (.step (.payload arc) later)

theorem Carries.credit {s : StoredSites p q} {r : HeldSites table p q} (h : Carries table s r) :
    r.energy=s.energy := by
  induction h with
  | done => rfl
  | step arc _ ih => exact congrArg (arc.cell.energy+·) ih

theorem Carries.active {s : StoredSites p q} {r : HeldSites table p q} (h : Carries table s r) :
    (Exchange.stored r).map Exchange.Record.active=Exchange.stored r := by
  induction h with
  | done => rfl
  | step arc _ ih => exact congrArg (_::·) ih

theorem Carries.cuts {s : StoredSites p q} {r : HeldSites table p q} (h : Carries table s r) :
    (Exchange.stored r).map (fun v => v.hi.point.1)=s.cuts := by
  induction h with
  | done => rfl
  | step arc _ ih => exact congrArg (_::·) ih

theorem carry (maximal : PointCertificate.Maximal Q) (s : StoredSites p b)
    (frame : s.Framed table) (inside : p.Inside b)
    (sorted : (p.point.1::s.cuts).Pairwise (· < ·))
    (full : ∀c∈Q, c.origin.1∈Ioo p.point.1 b.point.1 → c.origin.1∈s.cuts) :
    ∃r : HeldSites table p b,Carries table s r := by
  induction s with
  | done => exact ⟨_,.done _⟩
  | @step p q b c s ih =>
    obtain ⟨head,later⟩ := frame
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have lt : p.point.1<q.point.1 := first _ List.mem_cons_self
    have next : p.Consecutive Q q := by
      intro k m
      by_contra! bad
      rcases List.mem_cons.mp (full _ m ⟨bad.1,bad.2.trans_le s.order⟩) with same|before
      · exact bad.2.ne same
      · exact bad.2.asymm ((List.pairwise_cons.mp rest).1 _ before)
    obtain ⟨arc,rfl⟩ := cell maximal
      (show p.Inside q from fun v m h => inside v m ⟨h.1,h.2.trans s.order⟩) next lt c head
    have covered_ (k : C) (m : k∈Q) (pos : k.origin.1∈Ioo q.point.1 b.point.1) :
        k.origin.1∈s.cuts :=
      (List.mem_cons.mp (full k m ⟨lt.trans pos.1,pos.2⟩)).resolve_left pos.1.ne'
    obtain ⟨tail,same⟩ := ih later (fun v m h => inside v m ⟨lt.le.trans h.1,h.2⟩) rest covered_
    exact ⟨_,.step arc same⟩

theorem seeded {e f : X} (s : StoredSites (.equality e) (.equality f)) (frame : s.Framed table)
    (inside : (SiteEnd.equality e).Inside (.equality f)) (width : e.point.1<f.point.1)
    (cs : List C) (maximal : PointCertificate.Maximal cs.toFinset)
    (sorted : cs.Pairwise (fun a b => a.origin.1<b.origin.1))
    (keys : s.cuts=(cs.filter (certIn (e.point.1,f.point.1))).map (fun k => k.origin.1)++[f.point.1]) :
    ∃ r : HeldSites table (.equality e) (.equality f),Carries table s r := by
  apply carry maximal s frame inside
  · rw [keys]
    change (e.point.1::_).Pairwise (· < ·)
    rw [List.pairwise_cons,List.pairwise_append]
    refine ⟨?_,List.pairwise_map.mpr (sorted.filter _),List.pairwise_singleton _ _,?_⟩
    · intro x m
      rcases List.mem_append.mp m with left|right
      · obtain ⟨k,member,rfl⟩ := List.mem_map.mp left
        exact (show e.point.1<k.origin.1 ∧ k.origin.1<f.point.1 from of_decide_eq_true (List.mem_filter.mp member).2).1
      · exact (List.mem_singleton.mp right).symm ▸ width
    · intro x m y n
      obtain ⟨k,member,rfl⟩ := List.mem_map.mp m
      obtain rfl := List.mem_singleton.mp n
      exact (show e.point.1<k.origin.1 ∧ k.origin.1<f.point.1 from of_decide_eq_true (List.mem_filter.mp member).2).2
  · intro c mc pos
    rw [keys]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_filter.mpr
      ⟨List.mem_toFinset.mp mc,decide_eq_true pos⟩,rfl⟩)

end Seeding

end DCH.Merger
