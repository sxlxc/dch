module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.Compare
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical


namespace Axis
open Overlay
variable {x : Data} {A I : Inputs} {t : Params} {d high : Bool} {b : BoundRec}
  {S T : Finset Point} {H : Finset Shortcut}

theorem unique (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {u v : SiteEnd S T H} (a : b.matches t high u) (c : b.matches t high v) :
    u.point.1 = v.point.1 := by
  cases u <;> cases v
  case selected.selected =>
    exact congrArg Prod.fst (a.2.1.symm.trans c.2.1)
  case selected.equality => exact (Kind.noConfusion (a.1.symm.trans c.1))
  case equality.selected => exact (Kind.noConfusion (a.1.symm.trans c.1))
  case equality.equality e f =>
    obtain ⟨_,left,l,ml,al,onl⟩ := a
    obtain ⟨_,right,r,mr,ar,onr⟩ := c
    obtain rfl := Option.some.inj ((show b.line = some l from ml).symm.trans mr)
    have pair : (e.l,e.r) = (f.l,f.r) := by
      by_contra ne
      have eq := left.symm.trans right
      have x := e.edge.2.2.1
      have y := f.edge.2.2.1
      rcases edges_ordered upperVertex_x_injective e.edge f.edge ne with p|p <;>
        cases high <;> simp at eq <;> simp only [eq] at x p <;> linarith
    have s := (Compare.equality_x gp dis e al onl).2
    rw [(Prod.mk.inj pair).1,(Prod.mk.inj pair).2] at s
    exact s.symm.trans (Compare.equality_x gp dis f ar onr).2

def coord (t : Params) (A : Inputs) (x : Data) (d high : Bool) (b : BoundRec) : ℝ :=
  if h : ∃ e : SiteEnd (A.side d).toFinset (A.side (!d)).toFinset (x.family t (!d)),
      b.matches t high e then h.choose.point.1 else 0

def columns (t : Params) (A : Inputs) (x : Data) : Columns :=
  ⟨fun z => coord t A x z.polarity false z.lo,fun z => coord t A x z.polarity true z.hi⟩

theorem coord_eq (pad : TieBookWrapper.Padded I A)
    {e : SiteEnd (A.side d).toFinset (A.side (!d)).toFinset (x.family t (!d))}
    (a : b.matches t high e) : coord t A x d high b = e.point.1 := by
  have gp : GeneralPosition ((A.side d).toFinset ∪ (A.side (!d)).toFinset : Finset Point) := by
    cases d
    · exact pad.general
    rw [Finset.union_comm];exact pad.general
  have dis : Disjoint (A.side d).toFinset (A.side (!d)).toFinset := by
    cases d
    · exact pad.apart
    exact pad.apart.symm
  unfold coord
  rw [dite_eq_left (show ∃ v, b.matches t high v from ⟨e,a⟩)]
  exact unique gp dis (Exists.choose_spec _) a

theorem reflects (pad : TieBookWrapper.Padded I A) (cert : BareCertificate t A x) (d : Bool) :
    Reflects t (A.side (!d)).toFinset (A.side d).toFinset (x.family t d)
      (History.plain x (!d)) (columns t A x) := by
  intro z m p q l h
  have pol := (cert.directions (!d)).polarity z (Data.mem_serial.mp (List.mem_filter.mp m).1)
  change coord t A x z.polarity false z.lo = _ ∧ coord t A x z.polarity true z.hi = _
  rw [pol]
  cases d
  · exact ⟨coord_eq pad l,coord_eq pad h⟩
  exact ⟨coord_eq pad l,coord_eq pad h⟩

end Axis

end DCH.Unified.Merger.SpineCore.Init
