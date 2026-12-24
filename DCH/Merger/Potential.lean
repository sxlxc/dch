module

public import DCH.Geometry.Chain
import Mathlib.Tactic

/-! The stable per-input potential of Definition 22. Classification uses
the actual opposite upper closure and the extreme vertices of the union. -/

@[expose] public section
noncomputable section

namespace DCH.Merger
open scoped Classical

inductive Phase
  | unselected | selected | hidden | visible | deleted
  deriving DecidableEq

def Phase.credit (csp : ℕ) : Phase → ℕ
  | .unselected => csp + 3
  | .selected => 3
  | .hidden => 2
  | .visible => 1
  | .deleted => 0

def phase (S T selected : Finset Point) (p : Point) : Phase :=
  if p ∉ S then .deleted
  else if p ∈ interior (upperClosure T) then
    if p ∈ selected then .selected else .unselected
  else if p ∈ upperVertices (S ∪ T : Finset Point) then .visible else .hidden

def certificatePotential (A B selA selB : Finset Point) (csp : ℕ) :=
  (∑ p ∈ A, (phase A B selA p).credit csp) +
    ∑ p ∈ B, (phase B A selB p).credit csp

theorem certificatePotential_le (A B selA selB : Finset Point) (csp : ℕ) :
    certificatePotential A B selA selB csp ≤ (A.card+B.card)*(csp+3) := by
  have bound (S T Q : Finset Point) :
      (∑ p ∈ S, (phase S T Q p).credit csp) ≤ S.card*(csp+3) := by
    calc
      _ ≤ ∑ _p ∈ S, (csp+3) := Finset.sum_le_sum (by
        intro p _
        cases phase S T Q p <;> simp [Phase.credit])
      _ = _ := by simp
  simpa [certificatePotential,add_mul] using add_le_add (bound A B selA) (bound B A selB)

inductive BoundaryRole
  | equality | rayExit | verticalAlignment
  deriving DecidableEq

def BoundaryRole.credit : BoundaryRole → ℕ
  | .verticalAlignment => 1
  | _ => 0

/-- Definition 24. The nonselected-point credit of Definition 22 is held
by the point itself, and is not duplicated on a site boundary. -/
def sitePotential (outerLength : ℕ) (left right : BoundaryRole) (closed : Bool) : ℕ :=
  outerLength + 2 + left.credit + right.credit + closed.toNat

theorem establishLeft (n : ℕ) (r : BoundaryRole) (b : Bool) :
    sitePotential n .rayExit r b + 1 = sitePotential n .verticalAlignment r b := by
  simp [sitePotential,BoundaryRole.credit]; omega

/-- Selecting the pivot releases CSP units of point credit. With CSP≥5
this pays the two new vertical boundaries and one refinement step on an
open site. The outer split-array contents are partitioned between the children. -/
theorem split_site_credit {csp n l r : ℕ} (hc : 5 ≤ csp) (hs : l+r ≤ n)
    (u v : BoundaryRole) :
    1 + sitePotential l u .verticalAlignment false +
      sitePotential r .verticalAlignment v false + Phase.selected.credit csp ≤
      sitePotential n u v false + Phase.unselected.credit csp := by
  simp [sitePotential,BoundaryRole.credit,Phase.credit]
  omega

end DCH.Merger
