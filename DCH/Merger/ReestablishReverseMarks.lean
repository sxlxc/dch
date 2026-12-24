module

public import DCH.Merger.ReestablishArchiveIndexes
public import DCH.Merger.ReestablishOpening
public import DCH.Merger.GuardSiteCount
import Mathlib.Tactic

/-! Only the two ends of a genuinely reversed site are charged to the
reverse marker index. A crossing on the outside boundary of an ordinary
site does not require a spurious reverse record. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Historical
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "X" => EdgeEquality S T G
local notation "D" => discretize T G

private theorem at_boundary (e : X) :
    roof (UpperChain S) e.point.1 ≤ roof (UpperChain D) e.point.1 :=
  e.height.symm.le.trans (closure_iff_roof.mp (endpoint_mem (.equality e))).2

theorem Sites.reverse_marks {a b : P} (s : Sites table a b)
    (r : Opposite (K:=K) other s.bands)
    (range : ∀ e : X, e.point.1 ∈ Icc a.point.1 b.point.1) :
    ReverseMarks S T G (fields r.selections r.crossings) := by
  intro e f width neg
  obtain ⟨x,ex,xf⟩ := exists_between width
  obtain ⟨i,j,hit,_,_,mid,strict⟩ := s.negative_band
    ⟨(range e).1.trans ex.le,xf.le.trans (range f).2⟩ (neg x ⟨ex,xf⟩)
  obtain ⟨v,w,_,left,right,vm,wm,_⟩ := r.lookup_named i j hit
  have lo : e.point.1=i.point.1 := le_antisymm
    (le_of_not_gt (fun h => (strict _ ⟨h,ex.trans mid.2⟩).not_ge (at_boundary e)))
    (le_of_not_gt (fun h => (neg _ ⟨h,mid.1.trans xf⟩).not_ge (at_boundary i)))
  have hi : f.point.1=j.point.1 := le_antisymm
    (le_of_not_gt (fun h => (neg _ ⟨ex.trans mid.2,h⟩).not_ge (at_boundary j)))
    (le_of_not_gt (fun h => (strict _ ⟨mid.1.trans xf,h⟩).not_ge (at_boundary f)))
  have ei : e=i := SiteEnd.equality.inj (SiteEnd.column_injective (a₁:=.equality e) (a₂:=.equality i) lo)
  have fj : f=j := SiteEnd.equality.inj (SiteEnd.column_injective (a₁:=.equality f) (a₂:=.equality j) hi)
  rw [ei,fj]
  exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,(r.crossing_iff _).mpr vm,left⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,(r.crossing_iff _).mpr wm,right⟩)⟩

end Historical

end DCH.Merger
