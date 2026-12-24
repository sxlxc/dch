module

public import DCH.Merger.ReestablishMargin
import Mathlib.Tactic

/-! Extend the old working slab by the actual reverse margin of each
inward guard. The two optional margins use no splitter credit or new
selected origins. Their outer endpoints protect the surviving archives. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G

theorem Sites.append_assoc {a b c d : Old} (x : Sites table a b) (y : Sites table b c) (z : Sites table c d) :
    (x.append y).append z=x.append (y.append z) := by
  induction x with | done => rfl | step h t ih => exact congrArg (Sites.step h) (ih y)

structure Expanded {a b p q : Old} {all : Sites table a b} (s : all.Local p q) where
  low : Old
  high : Old
  front : Sites table a low
  back : Sites table high b
  left : Margin low p
  right : Margin q high
  prefix_eq : s.before=front.append (left.sites table)
  suffix_eq : s.after=(right.sites table).append back

def Expanded.localPart {a b p q : Old} {all : Sites table a b} {s : all.Local p q} (w : Expanded s) : all.Local w.low w.high :=
  ⟨w.front,(w.left.sites table).append (s.live.append (w.right.sites table)),w.back,by
    refine s.same.trans ?_
    rw [w.prefix_eq,w.suffix_eq]
    simp only [Sites.append_assoc]⟩

theorem Expanded.energies {a b p q : Old} {all : Sites table a b} {s : all.Local p q} (w : Expanded s) :
    w.localPart.before.energy=s.before.energy ∧ w.localPart.after.energy=s.after.energy := by
  change w.front.energy=_ ∧ w.back.energy=_
  rw [w.prefix_eq,w.suffix_eq,Sites.append_energy,Sites.append_energy,Margin.energy,Margin.energy,Nat.zero_add,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem Margin.left_selected {u p q : Old} (w : Margin u p) (s : Sites table p q) :
    ((w.sites table).append s).selected=s.selected := by
  cases w with | same => rfl | inverted => exact Finset.empty_union _

theorem Margin.right_selected {p q r : Old} (w : Margin q r) (s : Sites table p q) :
    (s.append (w.sites table)).selected=s.selected := by
  cases w with
  | same => rw [Margin.sites,Sites.append_done]
  | inverted => rw [Sites.append_selected]; exact Finset.union_empty _

theorem Expanded.selected {a b p q : Old} {all : Sites table a b} {s : all.Local p q} (w : Expanded s) :
    w.localPart.live.selected=s.live.selected := (w.left.left_selected _).trans (w.right.right_selected _)

theorem Sites.Local.expand {a b p q : Old} {all : Sites table a b} (s : all.Local p q) {l r center : ℝ}
    (ld : a.point.1≤l) (rd : r≤b.point.1) (lp : Choice false all.certs all.equalities l center p)
    (rq : Choice true all.certs all.equalities r center q) : ∃ w : Expanded s, w.low.toRight.1≤l ∧ r≤w.high.toLeft.1 := by
  obtain ⟨u,head,left,low,pre⟩ := s.left_margin ld lp
  obtain ⟨z,tail,right,high,post⟩ := s.right_margin rd rq
  exact ⟨⟨u,z,head,tail,left,right,pre,post⟩,low,high⟩

end DCH.Merger.Historical
