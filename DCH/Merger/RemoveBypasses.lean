module

public import DCH.Merger.ProtectedSources
public import DCH.Merger.LostEqualities
import Mathlib.Tactic

/-! # The local table of saved bridge bypasses

Each incident union edge and each lost equality partner is visited once
as a damaged bridge. For either end of such a bridge the rule uses the
surviving contact, or the saved splice neighbor towards the bridge.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

namespace SpliceView.Valid
variable {v : SpliceView} {S S' : Finset Point} (h : v.Valid S S')
include h

theorem old_left_link {t : Point} (target : v.leftEnd = some t) :
    Adjacent (upperVertices S) t v.old := by
  let pre := v.prefixPart ++ [t]
  let post := v.rightEnd.toList ++ v.suffixPart
  have chain : BaseChain S (pre ++ v.old::post) := by
    simpa [pre,post,SpliceView.oldList,target,List.append_assoc] using h.before
  simpa [links,pre] using (links_valid chain).prev_ok

theorem old_right_link {t : Point} (target : v.rightEnd = some t) :
    Adjacent (upperVertices S) v.old t := by
  let pre := v.prefixPart ++ v.leftEnd.toList
  have chain : BaseChain S (pre ++ v.old::t::v.suffixPart) := by
    simpa [pre,SpliceView.oldList,target,List.append_assoc] using h.before
  simpa [links] using (links_valid chain).next_ok

theorem left_target_covers {t p : Point} (target : v.leftEnd = some t) (pv : p ∈ upperVertices S)
    (before : p.1 < v.old.1) : p.1 ≤ t.1 :=
  le_of_not_gt (fun passed => before.not_ge ((h.old_left_link target).2.2.2 p pv passed))

theorem right_target_covers {t p : Point} (target : v.rightEnd = some t) (pv : p ∈ upperVertices S)
    (after : v.old.1 < p.1) : t.1 ≤ p.1 := (h.old_right_link target).2.2.2 p pv after

theorem left_target_outside {T : Finset Point} {x t p : Point}
    (old : Adjacent (upperVertices (S ∪ T : Finset Point)) x v.old) (xt : x ∈ T)
    (target : v.leftEnd = some t) (pv : p ∈ upperVertices S) (outside : p ∉ upperClosure T)
    (span : p.1 ∈ Ioo x.1 v.old.1) : t ∉ upperClosure T := by
  intro inside
  have edge := h.old_left_link target
  have sup (q : Point) (hq : q ∈ S ∪ T) := (le_edgeHeight_iff _ _ _).mp
    (upperEdge_support old _ (subset_upperClosure _ hq))
  have same := dual_eq_slope old.2.2.1
  obtain ⟨w,ws,eq,above⟩ := protected_arc_above (upperVertices_subset _ edge.2.1) xt pv.1 outside
    (fun q hq => same ▸ sup q (Finset.mem_union_left T hq)) (fun q hq => sup q (Finset.mem_union_right S hq))
    ((uIcc_of_le old.2.2.1.le) ▸ ⟨span.1.le,span.2.le⟩) t inside
    ((uIcc_of_le span.2.le) ▸ ⟨h.left_target_covers target pv span.2,edge.2.2.1.le⟩)
  exact above.not_ge (upperVertex_top edge.1 (eq ▸ ws))

theorem right_target_outside {T : Finset Point} {x t p : Point}
    (old : Adjacent (upperVertices (S ∪ T : Finset Point)) v.old x) (xt : x ∈ T)
    (target : v.rightEnd = some t) (pv : p ∈ upperVertices S) (outside : p ∉ upperClosure T)
    (span : p.1 ∈ Ioo v.old.1 x.1) : t ∉ upperClosure T := by
  intro inside
  have edge := h.old_right_link target
  have sup (q : Point) (hq : q ∈ S ∪ T) := (le_edgeHeight_iff _ _ _).mp
    (upperEdge_support old _ (subset_upperClosure _ hq))
  have same := dual_eq_slope old.2.2.1
  obtain ⟨w,ws,eq,above⟩ := protected_arc_above (upperVertices_subset _ edge.1) xt pv.1 outside
    (fun q hq => sup q (Finset.mem_union_left T hq)) (fun q hq => same ▸ sup q (Finset.mem_union_right S hq))
    ((uIcc_of_ge old.2.2.1.le) ▸ ⟨span.1.le,span.2.le⟩) t inside
    ((uIcc_of_ge span.1.le) ▸ ⟨edge.2.2.1.le,h.right_target_covers target pv span.1⟩)
  exact above.not_ge (upperVertex_top edge.2.1 (eq ▸ ws))

end SpliceView.Valid

namespace RemoveBridges
abbrev Edge := Point × Point

def damaged (incident : Finset Edge) (lost : Finset Point) (partner : Point → Edge) :=
  incident ∪ lost.image partner

theorem damaged_card {C : Set Point} (mono : InjOn Prod.fst C) (removed : Point)
    {incident : Finset Edge} (edges : ∀ e ∈ incident, Adjacent C e.1 e.2)
    (touch : ∀ e ∈ incident, e.1 = removed ∨ e.2 = removed)
    {lost : Finset Point} (bounded : lost.card ≤ 4) (partner : Point → Edge) :
    (damaged incident lost partner).card ≤ 6 := by
  have small := closed_spans_at_most_two mono edges removed.1
  have all : incident.filter (fun e => removed.1 ∈ Icc e.1.1 e.2.1) = incident := by
    apply Finset.filter_eq_self.mpr
    intro e he
    rcases touch e he with eq|eq
    · exact eq ▸ ⟨le_rfl,(edges e he).2.2.1.le⟩
    · exact eq ▸ ⟨(edges e he).2.2.1.le,le_rfl⟩
  rw [all] at small
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add small ((Finset.card_image_le).trans bounded)).trans (by decide))

/-- Each endpoint is optional. A missing neighbor, a locally inside
target, or coincident source and target produces no directed jump. -/
def entry (source : Option Point) (contact removed : Point) (neighbor : Option Point)
    (partner : Finset Point) : Option Edge := do
  let s ← source
  let t ← if contact = removed then neighbor else some contact
  if t ∉ upperClosure partner ∧ s ≠ t then some (s,t) else none

def records (E : Finset Edge) (get : Edge → Bool → Option Edge) : Finset Edge :=
  (((E.product Finset.univ).image (fun (p : Edge × Bool) => get p.1 p.2)).eraseNone)

theorem records_card (E : Finset Edge) (get : Edge → Bool → Option Edge) :
    (records E get).card ≤ 2*E.card := by
  calc
    _ ≤ ((E.product Finset.univ).image (fun (p : Edge × Bool) => get p.1 p.2)).card := Finset.card_eraseNone_le _
    _ ≤ (E.product (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = _ := by simp [Nat.mul_comm]

end RemoveBridges
end DCH.Merger
