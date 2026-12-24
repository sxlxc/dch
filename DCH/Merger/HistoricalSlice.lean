module

public import DCH.Merger.GuardedWings
import Mathlib.Tactic

/-! Recover the actual old site records of a working slab from the previous
archive. Both boundary handles refer to records in a single ordered thread.
A split reuses each saved splitter and apportions the old stored credit. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "E" => EdgeEquality S V G
local notation "C" => PointCertificate S V G

def Sites.append {a b c : Old} : Sites table a b → Sites table b c → Sites table a c
  | .done _,tail => tail
  | .step cell s,tail => .step cell (s.append tail)

theorem Sites.append_records {a b c : Old} (s : Sites table a b) (t : Sites table b c) :
    (s.append t).records=s.records++t.records := by
  induction s with
  | done => rfl
  | step _ _ ih => exact congrArg (_::·) (ih t)

theorem Sites.append_energy {a b c : Old} (s : Sites table a b) (t : Sites table b c) :
    (s.append t).energy=s.energy+t.energy := by
  induction s with
  | done => simp [append,energy]
  | step _ _ ih => simp only [append,energy,ih,Nat.add_assoc]

theorem Sites.cuts_keys {a b : Old} (s : Sites table a b) : s.cuts=s.records.map (fun a => a.point.1) := by
  induction s with
  | done => rfl
  | step _ _ ih => exact congrArg (_::·) ih

theorem Sites.splitAt {a b : Old} (s : Sites table a b) (p : Old) (mem : p∈a::s.records) :
    ∃ (left : Sites table a p) (right : Sites table p b), s=left.append right := by
  induction s with
  | done a =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨.done _,.done _,rfl⟩
  | @step a b c cell tail ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨.done _,.step cell tail,rfl⟩
    · obtain ⟨l,r,eq⟩ := ih later
      exact ⟨.step cell l,r,eq ▸ rfl⟩

def siteCert : Old → List C | .selected p => [p] | .equality _ => []
def siteContact : Old → List E | .selected _ => [] | .equality e => [e]

def Sites.certs {a b : Old} (s : Sites table a b) := ((a::s.records).flatMap siteCert).toFinset
def Sites.equalities {a b : Old} (s : Sites table a b) := ((a::s.records).flatMap siteContact).toFinset

theorem Sites.index {a b : Old} (s : Sites table a b) (p : Old) :
    p∈ends s.certs s.equalities ↔ p∈a::s.records := by
  have cert (c : C) : c∈s.certs ↔ .selected c∈a::s.records := by
    constructor
    · intro h
      obtain ⟨q,mem,rel⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
      cases q with
      | selected z => exact List.mem_singleton.mp rel ▸ mem
      | equality => cases rel
    · intro h
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨.selected c,h,List.mem_cons_self⟩)
  have eq (e : E) : e∈s.equalities ↔ .equality e∈a::s.records := by
    constructor
    · intro h
      obtain ⟨q,mem,rel⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
      cases q with
      | selected => cases rel
      | equality f => exact List.mem_singleton.mp rel ▸ mem
    · intro h
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨.equality e,h,List.mem_cons_self⟩)
  cases p with
  | selected c => simpa [ends] using cert c
  | equality e => simpa [ends] using eq e

structure Sites.Local {a b : Old} (archive : Sites table a b) (p q : Old) where
  before : Sites table a p
  live : Sites table p q
  after : Sites table q b
  same : archive=before.append (live.append after)

theorem Sites.slice {a b : Old} (s : Sites table a b) {p q : Old}
    (lp : p∈a::s.records) (rq : q∈a::s.records) (strict : p.point.1<q.point.1) : Nonempty (s.Local p q) := by
  obtain ⟨before,rest,eq⟩ := s.splitAt p lp
  have later : q∈p::rest.records := by
    rw [eq,Sites.append_records] at rq
    rcases List.mem_cons.mp rq with h|h
    · exact (strict.not_ge (h ▸ before.order)).elim
    · rcases List.mem_append.mp h with prefix_|remain
      · exact (strict.not_ge (before.record_range _ prefix_).2).elim
      · exact .tail _ remain
  obtain ⟨live,after,split_⟩ := rest.splitAt q later
  exact ⟨before,live,after,split_ ▸ eq⟩

theorem Sites.Local.indexed {a b p q : Old} {s : Sites table a b} (loc : s.Local p q) (z : Old) (mem : z∈loc.live.records) :
    z∈ends s.certs s.equalities := by
  apply (s.index z).mpr
  rw [loc.same,Sites.append_records,Sites.append_records]
  exact .tail _ (List.mem_append_right _ (List.mem_append_left _ mem))

theorem Sites.Local.cover {a b p q : Old} {s : Sites table a b} (loc : s.Local p q) : loc.live.Covers s.selected := by
  intro v hv range old
  have all := s.covers_selected v hv ⟨loc.before.order.trans_lt range.1,range.2.trans_le loc.after.order⟩ old
  rw [loc.same,Sites.cuts_keys,Sites.append_records,Sites.append_records] at all
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp all
  rcases List.mem_append.mp hz with lo|next
  · exact (range.1.not_ge (eq ▸ (loc.before.record_range _ lo).2)).elim
  · rcases List.mem_append.mp next with here|hi
    · rw [Sites.cuts_keys]
      exact List.mem_map.mpr ⟨z,here,eq⟩
    · exact (range.2.not_ge (eq ▸ (loc.after.record_range _ hi).1.le)).elim

theorem Sites.Local.account {a b p q : Old} {s : Sites table a b} (loc : s.Local p q) :
    s.energy=loc.before.energy+loc.live.energy+loc.after.energy := by
  exact (congrArg Sites.energy loc.same).trans (by rw [Sites.append_energy,Sites.append_energy,Nat.add_assoc])

end DCH.Merger.Historical
