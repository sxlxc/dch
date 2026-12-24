module

public import DCH.Merger.InsideGuard
import Mathlib.Tactic

/-! Both working-slab choices in Section 9.3. On the outer side one
extends to the nearest directional ray/equality. On the inner side the
named equality lies on the edited incident edge, towards its old tip. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "E" => EdgeEquality S V G
local notation "C" => PointCertificate S V G
local notation "Prior" => discretize V G

inductive Choice (d : Bool) (Q : Finset C) (X : Finset E) (x center : ℝ) : End → Prop
  | outside {p : End} (near : Nearest d Q X p x) (sign : x∈forwardZone S V G) : Choice d Q X x center p
  | inside (e : E) (inc : SiteEnd.equality e∈ends Q X) (arc : key d x<key d e.point.1 ∧ key d e.point.1<key d center)
      (closest : Nearest (!d) Q X (.equality e) x) (inner : x∉forwardZone S V G) : Choice d Q X x center (.equality e)

theorem Choice.record {d Q X x center p} (ch : Choice (S:=S) (V:=V) (G:=G) d Q X x center p) : p∈ends Q X := by
  cases ch with | outside h _ => exact h.1 | inside _ h _ _ => exact h

theorem Choice.bound {d Q X x center p} (ch : Choice (S:=S) (V:=V) (G:=G) d Q X x center p) (before : key d x<key d center) :
    key d p.point.1<key d center := by
  cases ch with
  | outside h _ => exact (owner_before d p).trans_lt (h.2.1.trans_lt before)
  | inside _ _ arc _ => exact arc.2

theorem Choice.guardCase {d Q X x center p} (ch : Choice (S:=S) (V:=V) (G:=G) d Q X x center p) :
    Nearest d Q X p x ∨ key d x≤key d p.point.1 := by
  cases ch with | outside h _ => exact .inl h | inside _ _ arc _ => exact .inr arc.1.le

theorem Choice.marks {d Q X x center p} (ch : Choice (S:=S) (V:=V) (G:=G) d Q X x center p)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) :
    ((fields Q X).filter (fun z => key d z.1∈Ioo (key d p.point.1) (key d x))).card≤3 := by
  rcases ch.guardCase with h|h
  · exact nearest_three d h apart
  · simp [Ioo_eq_empty_of_le h]

theorem Sites.choose {a b : End} (archive : Sites table a b) (d : Bool) (x center : ℝ) (ord : key d x<key d center)
    (domain : x∈Icc a.point.1 b.point.1) (tipInner : InnerSpan (UpperChain Prior) center) (tip : roof (UpperChain S) center<roof (UpperChain Prior) center)
    (end_ : ∃ p∈a::archive.records, key d (face d p).1≤key d x) :
    ∃ p : End, Choice d archive.certs archive.equalities x center p := by
  by_cases outer : x∈forwardZone S V G
  · obtain ⟨z,mem,le⟩ := end_
    obtain ⟨p,near⟩ := nearest d archive.certs archive.equalities x ⟨z,(archive.index z).mpr mem,le⟩
    exact ⟨p,.outside near outer⟩
  · have neg : roof (UpperChain Prior) x<roof (UpperChain S) x := lt_of_not_ge outer
    obtain ⟨e,f,em,fm,before,after_,negative,nearL,nearR⟩ := archive.inside_contacts domain neg
    have neq (j : E) : j.point.1≠center := by
      intro eq
      have old := j.facing
      rw [←discretize_exact] at old
      exact old.2 (interior_iff_roof.mpr ⟨eq ▸ tipInner,j.height.trans_lt (eq ▸ tip)⟩)
    cases d with
    | false =>
      have bound : f.point.1≤center := le_of_not_gt (fun lt => (negative center ⟨before.trans ord,lt⟩).not_ge tip.le)
      exact ⟨.equality f,.inside f ((archive.index _).mpr fm) ⟨after_,lt_of_le_of_ne bound (neq f)⟩ nearR outer⟩
    | true =>
      have ord' : center<x := neg_lt_neg_iff.mp ord
      have bound : center≤e.point.1 := le_of_not_gt (fun lt => (negative center ⟨lt,ord'.trans after_⟩).not_ge tip.le)
      exact ⟨.equality e,.inside e ((archive.index _).mpr em) ⟨neg_lt_neg before,neg_lt_neg (lt_of_le_of_ne bound (neq e).symm)⟩ nearL outer⟩

end DCH.Merger.Historical
