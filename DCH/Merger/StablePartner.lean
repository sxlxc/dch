module

public import DCH.Merger.ReportedBridge
import Mathlib.Tactic

/-! # The equality partner of a surviving mixed union edge

Finite transverse partners use an open horizontal span. A left end ray
uses an open left bound and a closed right bound, and a right end ray
uses the reflected convention. These conventions distinguish both
incident bridges when the ray tip itself is a union vertex.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set

inductive EventTag where
  | finite | leftRay | rightRay
  deriving DecidableEq

def EventTag.InSpan (t : EventTag) (l r : Point) (x : ℝ) : Prop :=
  match t with
  | .finite => x ∈ Ioo l.1 r.1
  | .leftRay => l.1 < x ∧ x ≤ r.1
  | .rightRay => l.1 ≤ x ∧ x < r.1

theorem event_edge_unique {C : Set Point} (mono : InjOn Prod.fst C) {l r a b : Point}
    (old : Adjacent C l r) (other : Adjacent C a b) (tag : EventTag) {x : ℝ}
    (first : tag.InSpan l r x) (second : tag.InSpan a b x) : (l,r)=(a,b) := by
  by_contra diff
  rcases edges_ordered mono old other diff with before | after <;>
    cases tag <;> simp only [EventTag.InSpan,mem_Ioo] at * <;> grind

/-- A retained tagged equality with surviving old union endpoints keeps
its bridge. Consequently a newly scheduled search on the same surviving
edge can only be necessary if its tagged partner was affected. -/
theorem surviving_edge_same_partner {U V : Finset Point} {l r a b : Point}
    (shrink : upperClosure V ⊆ upperClosure U) (old : Adjacent (upperVertices U) l r)
    (hl : l ∈ V) (hr : r ∈ V) (assigned : Adjacent (upperVertices V) a b)
    (tag : EventTag) {x : ℝ} (oldPartner : tag.InSpan l r x) (newPartner : tag.InSpan a b x) :
    (a,b)=(l,r) := event_edge_unique upperVertex_x_injective assigned (adjacent_persists old shrink hl hr)
      tag newPartner oldPartner

/-- List the old edges requiring removal by incidence or loss of the
linked tagged equality. Physical identity includes the end-ray tag. -/
def RemoveBridges.affected {ι : Type*} [DecidableEq ι] (old : Finset (Point × Point))
    (removed : Point) (partner : Point × Point → ι) (lost : Finset ι) :=
  old.filter fun e => e.1=removed ∨ e.2=removed ∨ partner e ∈ lost

/-- If a directional search revisits a surviving edge for which a new
partner record is requested, the former tagged record must be among the
lost events provided retained records are reused. -/
theorem RemoveBridges.researched_old_affected {ι : Type*} [DecidableEq ι] (E : Finset (Point × Point))
    (r : Point) (partner : Point × Point → ι) (lost : Finset ι) {e : Point × Point} (old : e ∈ E)
    (searched : e ∉ E.filter (fun f => f.1 ≠ r ∧ f.2 ≠ r ∧ partner f ∉ lost)) :
    e ∈ affected E r partner lost := by
  simp_all [affected]
  tauto

end DCH.Merger
