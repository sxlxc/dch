module

public import DCH.Geometry.Vertices
import Mathlib.Tactic

/-! §4's generic-position condition. Three input-pair lines incident to
the same input are necessarily concurrent. The third test excludes only
concurrences which are not forced by a common endpoint. -/

@[expose] public section

namespace DCH

/-- A nonvertical affine graph with value `dual line x`. -/
def OnLine (line p : Point) : Prop := dual line p.1 = p.2

noncomputable def joinLine (p q : Point) : Point := (edgeSlope p q, edgeSlope p q * p.1 - p.2)

theorem onLine_join_left (p q : Point) : OnLine (joinLine p q) p := by
  simp [OnLine, joinLine, dual]

theorem onLine_join_right {p q : Point} (h : p.1 ≠ q.1) : OnLine (joinLine p q) q := by
  dsimp [OnLine, joinLine, dual, edgeSlope]
  field_simp [sub_ne_zero.mpr h.symm]
  ring

/-- Pair-defined lines retain at least two distinct endpoint records. -/
def PairLine (S : Set Point) (l : Point) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ OnLine l p ∧ OnLine l q

def NoThreeCollinear (S : Set Point) : Prop :=
  ∀ l, ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, OnLine l p → OnLine l q → OnLine l r →
    p = q ∨ p = r ∨ q = r

/-- With distinct abscissas, all input-pair lines are nonvertical. If no
three inputs are collinear, concurrence at an input is exactly the
forced incidence of three pairs that share this endpoint. -/
structure GeneralPosition (S : Set Point) : Prop where
  columns : S.InjOn Prod.fst
  triples : NoThreeCollinear S
  concurrency : ∀ a b c, PairLine S a → PairLine S b → PairLine S c →
    a ≠ b → a ≠ c → b ≠ c → ∀ z, OnLine a z → OnLine b z → OnLine c z → z ∈ S

theorem GeneralPosition.mono {S T : Set Point} (h : GeneralPosition S) (hT : T ⊆ S) :
    GeneralPosition T := by
  have liftLine : ∀ l, PairLine T l → PairLine S l := by
    rintro l ⟨p,hp,q,hq,hn,hl,hr⟩
    exact ⟨p,hT hp,q,hT hq,hn,hl,hr⟩
  refine ⟨h.columns.mono hT,fun l p hp q hq r hr => h.triples l p (hT hp) q (hT hq) r (hT hr),?_⟩
  intro a b c ha hb hc hab hac hbc z hza hzb hzc
  have hz := h.concurrency a b c (liftLine _ ha) (liftLine _ hb) (liftLine _ hc)
    hab hac hbc z hza hzb hzc
  obtain ⟨p,hp,q,hq,hpq,hpa,hqa⟩ := ha
  rcases h.triples a p (hT hp) q (hT hq) z hz hpa hqa hza with h | h | h
  · contradiction
  · exact h ▸ hp
  · exact h ▸ hq

/-- Four input records suffice to refute a literal prohibition on three
concurrent pair-defined lines, even with the other genericity tests. -/
theorem forced_concurrence {S : Set Point} (hx : S.InjOn Prod.fst) (ht : NoThreeCollinear S)
    {p a b c : Point} (hp : p ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ u v w, PairLine S u ∧ PairLine S v ∧ PairLine S w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      OnLine u p ∧ OnLine v p ∧ OnLine w p := by
  have other (q : Point) (hq : q ∈ S) (hn : p ≠ q) :
      OnLine (joinLine p q) q := onLine_join_right (fun he => hn (hx hp hq he))
  have pair (q : Point) (hq : q ∈ S) (hn : p ≠ q) : PairLine S (joinLine p q) :=
    ⟨p,hp,q,hq,hn,onLine_join_left ..,other q hq hn⟩
  have ne (u v : Point) (hu : u ∈ S) (hv : v ∈ S) (hpu : p ≠ u) (hpv : p ≠ v) (huv : u ≠ v) :
      joinLine p u ≠ joinLine p v := by
    intro he
    have hv' : OnLine (joinLine p u) v := he ▸ other v hv hpv
    exact (ht _ p hp u hu v hv (onLine_join_left ..) (other u hu hpu) hv').elim hpu
      (fun h => h.elim hpv huv)
  exact ⟨_,_,_,pair a ha hpa,pair b hb hpb,pair c hc hpc,
    ne _ _ ha hb hpa hpb hab,ne _ _ ha hc hpa hpc hac,ne _ _ hb hc hpb hpc hbc,
    onLine_join_left ..,onLine_join_left ..,onLine_join_left ..⟩

end DCH
