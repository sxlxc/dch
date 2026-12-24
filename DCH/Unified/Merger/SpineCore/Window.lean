module
public import DCH.Unified.Merger.SpineCore.Trace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}
  {a e p q : SiteEnd S V H} {table : CandidateTable S} {d : Bool} {y mid : ℝ}
  {A I : Inputs} {x : Data} {b : Bool} {c : Columns} {z : SiteData}
open Cross (Stu Model)
variable {w : History.Guarded τ S V T H L ss us v l r own} {query : Point} {bound : ℝ}

def Check (τ : Params) (A : Inputs) (b d : Bool) (query : Point) (c : Columns)
    (bound : ℝ) (z : SiteData) :=
  ∃ hit rev, Test τ A b false d query z hit rev ∧
    (hit = true ↔ Pin.column c d z = bound ∧ key d bound ≤ key d query.1) ∧
    (hit = true → rev = false)

theorem feasible (s : Sites table a e) (ch : Historical.Choice d s.certs s.equalities y mid p)
    (exact_ : Exact s d y p) (mq : q ∈ ends s.certs s.equalities)
    (le : key d p.point.1 ≤ key d q.point.1) :
    key d (face d q).1 ≤ key d y ↔ q.point.1 = p.point.1 ∧ key d p.point.1 ≤ key d y := by
  constructor
  · intro good
    exact ⟨key_inj d ((exact_ _ mq good).antisymm le),le.trans ((owner_before d q).trans good)⟩
  rintro ⟨eq,before⟩
  rw [SiteEnd.column_injective eq]
  cases ch with
  | outside near => exact near.2.1
  | inside _ _ arc => exact (arc.1.not_ge before).elim

theorem forward_check (s : Sites table a e)
    (ch : Historical.Choice d s.certs s.equalities query.1 mid p)
    (ex : Exact s d query.1 p) (mq : q ∈ ends s.certs s.equalities)
    (le : key d p.point.1 ≤ key d q.point.1)
    (match_ : (Pin.edge d z).matches τ d q) (col : Pin.column c d z = q.point.1)
    (one : S = Stu A (!b)) (two : V = Stu A b) :
    Check τ A b d query c p.point.1 z := by
  subst S V
  refine ⟨decide (key d (face d q).1 ≤ key d query.1),false,Test.fw match_ (by simp),?_,fun _ => rfl⟩
  rw [decide_eq_true_eq,col,feasible s ch ex mq le]

theorem not_vertex (P : History.Pair τ S V H L ss us) {a : Point} (m : a ∈ upperVertices V)
    (i : EdgeEquality S V H) : a.1 ≠ i.point.1 := by
  obtain ⟨j,eq⟩ := P.strip.toGeometry.cross P.strip.lo P.strip.hi i (P.range i)
  rw [←eq]
  exact j.no_vertex m

theorem sign_or {Q X} (ch : Historical.Choice d Q X y mid p) :
    y ∈ forwardZone S V H ∨ key d y < key d p.point.1 := by
  cases ch with
  | outside _ sign => exact .inl sign
  | inside _ _ arc => exact .inr arc.1

theorem reverse_limits (sharp : Sharp w) (i j : EdgeEquality S V H)
    (low : w.faces.p.point.1 ≤ i.point.1) (high : j.point.1 ≤ w.faces.q.point.1)
    (lt : i.point.1 < j.point.1)
    (mi : SiteEnd.equality i ∈ ends w.pair.archive.certs w.pair.archive.equalities)
    (mj : SiteEnd.equality j ∈ ends w.pair.archive.certs w.pair.archive.equalities)
    (neg : ∀ y ∈ Ioo i.point.1 j.point.1, roof (UpperChain (discretize V H)) y <
      roof (UpperChain S) y) : l.1 < i.point.1 ∧ j.point.1 < r.1 := by
  have left : l.1 < j.point.1 := lt_of_not_ge (fun bad =>
    lt.not_ge ((show j.point.1 ≤ w.faces.p.point.1 from sharp.1 _ mj bad).trans low))
  have right : i.point.1 < r.1 := lt_of_not_ge (fun bad => lt.not_ge (high.trans
    (neg_le_neg_iff.mp (sharp.2 _ mi (neg_le_neg bad)))))
  constructor
  · have diff := not_vertex w.pair (w.facts.valid.old_left_link w.facts.west).1 i
    rcases sign_or w.faces.first with sign|arc
    · exact lt_of_not_ge fun bad => (neg _ ⟨bad.lt_of_ne diff.symm,left⟩).not_ge sign
    · exact lt_of_lt_of_le arc low
  have diff := not_vertex w.pair (w.facts.valid.old_right_link w.facts.east).2.1 j
  rcases sign_or w.faces.last with sign|arc
  · exact lt_of_not_ge fun bad => (neg _ ⟨right,bad.lt_of_ne diff⟩).not_ge sign
  · exact high.trans_lt (neg_lt_neg_iff.mp arc)

end Seek

end DCH.Unified.Merger.SpineCore
