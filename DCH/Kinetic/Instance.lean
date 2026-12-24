module

public import DCH.Kinetic.Refresh
public import Cslib.Algorithms.Lean.TimeM

/-! Interface of the insertion-history kinetic heap supplied to Lemma 7,
and its realized local rebuild on surviving answer handles. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild Envelope

def MonotoneTime (last : Option ℝ) (t : ℝ) := ∀ u ∈ last, u ≤ t

def Minimum (S : Finset Point) (t : ℝ) : Option Point → Prop
  | none => S = ∅
  | some p => p ∈ S ∧ t ∈ activity S p

/-- A real implementation supplies the call costs, including all retained
state and the potential witnessing the common amortized bound. A fresh
empty heap can start directly at any current time. -/
structure Instance (H : Type) (D : ℕ → ℕ) where
  rep : H → Finset Point → Option ℝ → ℕ → Prop
  empty : Option ℝ → H
  insert : H → Point → TimeM ℕ H
  delete : H → Point → TimeM ℕ H
  query : H → ℝ → TimeM ℕ (H × Option Point)
  potential : H → ℕ
  space : H → ℕ
  factor : ℕ
  empty_rep : ∀ t, rep (empty t) ∅ t 0
  empty_credit : ∀ t, potential (empty t) = 0
  space_bound : ∀ {h S t n}, rep h S t n → space h ≤ factor*(n+1)
  insert_ok : ∀ {h S t n}, rep h S t n → ∀ a, a ∉ S →
    let next := insert h a
    rep next.ret (Insert.insert a S) t (n+1) ∧
      next.time + potential next.ret ≤ potential h + factor*logBudget (n+1)
  delete_ok : ∀ {h S t n}, rep h S t n → ∀ a ∈ S,
    let next := delete h a
    rep next.ret (S.erase a) t n ∧
      next.time + potential next.ret ≤ potential h + factor*(D n+1)
  query_ok : ∀ {h S t n}, rep h S t n → ∀ u, MonotoneTime t u →
    let next := query h u
    rep next.ret.1 S (some u) n ∧ Minimum S u next.ret.2 ∧
      next.time + potential next.ret.1 ≤ potential h + factor

def Instance.load {H D} (A : Instance H D) (h : H) : List Point → TimeM ℕ H
  | [] => pure h
  | a::as => do let h' ← A.insert h a; A.load h' as

theorem Instance.load_ok {H D} (A : Instance H D) (l : List Point) {h S t n}
    (ok : A.rep h S t n) (nd : l.Nodup) (fresh : ∀ p ∈ l, p ∉ S) :
    let ret := A.load h l
    A.rep ret.ret (S ∪ l.toFinset) t (n+l.length) ∧
      ret.time + A.potential ret.ret ≤ A.potential h + l.length*(A.factor*logBudget (n+l.length)) := by
  induction l generalizing h n S with
  | nil => simpa [load] using ok
  | cons p ps ih =>
    obtain ⟨hnd,hrest⟩ := List.nodup_cons.mp nd
    obtain ⟨hr,hc⟩ := A.insert_ok ok p (fresh p (by simp))
    obtain ⟨hrep,ht⟩ := ih hr hrest (by
      intro x hx; simp only [Finset.mem_insert,not_or]
      exact ⟨fun e => hnd (e ▸ hx),fresh x (by simp [hx])⟩)
    have hn : n+1+ps.length = n+(p::ps).length := by simp; omega
    rw [hn] at hrep ht
    refine ⟨by simpa [load,Finset.union_insert] using hrep,?_⟩
    have hmon := Nat.mul_le_mul_left A.factor (logBudget_mono (show n+1 ≤ n+(p::ps).length by simp))
    simp only [load,TimeM.time_bind,TimeM.ret_bind]
    have he : (p::ps).length*(A.factor*logBudget (n+(p::ps).length)) =
        ps.length*(A.factor*logBudget (n+(p::ps).length)) + A.factor*logBudget (n+(p::ps).length) :=
      Nat.succ_mul ..
    omega

def Instance.build {H D} (A : Instance H D) (t : Option ℝ) (S : Finset Point) := A.load (A.empty t) S.toList

theorem Instance.build_ok {H D} (A : Instance H D) (t : Option ℝ) (S : Finset Point) :
    let b := A.build t S
    A.rep b.ret S t S.card ∧ b.time + A.potential b.ret ≤ S.card*(A.factor*logBudget S.card) := by
  simpa [build,A.empty_credit] using A.load_ok S.toList (A.empty_rep t) S.nodup_toList (by simp)

/-- Point handles eligible to reinsert are precisely the active set.
The black-box store may still hold other live lines until this snapshot. -/
structure Store {H D} (A : Instance H D) (t : Option ℝ) (s : Secondary Point) where
  data : H
  correct : A.rep data s.held t s.history

def storeCharge {H D} (A : Instance H D) (limit : ℕ) :=
  A.factor*logBudget limit + A.factor + 2

/-- If history exceeds twice current usage, replace the old secondary by
a snapshot at the same time and reclaim the old representation. -/
def Instance.compact {H D} (A : Instance H D) (h : H) (t : Option ℝ) (active : Finset Point) (n : ℕ) :
    TimeM ℕ H :=
  if 2*active.card < n then
    let b := A.build t active
    ⟨b.ret,b.time+A.space h+active.card+1⟩
  else ⟨h,0⟩

theorem Instance.compact_ok {H D} (A : Instance H D) {h held t n} (rep : A.rep h held t n)
    (active : Finset Point) (included : active ⊆ held) (inserted : held.card ≤ n) (B : ℕ) (cap : n ≤ B) :
    let s := Secondary.normalize active held n included inserted
    let out := A.compact h t active n
    A.rep out.ret s.held t s.history ∧
      out.time + A.potential out.ret ≤ A.potential h + 2*storeCharge A B * Secondary.reclaim active n := by
  by_cases hc : 2*active.card < n
  · obtain ⟨hb,ht⟩ := A.build_ok t active
    refine ⟨by simpa [compact,Secondary.normalize,hc] using hb,?_⟩
    simp only [compact,hc,ite_true,Secondary.reclaim]
    have hsz := A.space_bound rep
    have ha : active.card ≤ n := (Finset.card_le_card included).trans inserted
    have hlog := logBudget_mono (ha.trans cap)
    have hbound := Nat.mul_le_mul ha (Nat.mul_le_mul_left A.factor hlog)
    have hone : 1 ≤ n := by omega
    unfold storeCharge
    nlinarith [Nat.mul_le_mul_left A.factor hone]
  · exact ⟨by simpa [compact,Secondary.normalize,hc] using rep,by simp [compact,Secondary.reclaim,hc]⟩

end DCH.Kinetic
