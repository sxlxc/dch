module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Equality
public import DCH.Unified.Merger.PhysMergerFinal.Inspect
import Mathlib.Tactic

/-! Interpret the machine flags using the original header and either
of the two possible orientations. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value low high : Word}


theorem Work.Decides.reuse (flag : w.Decides z east value) :
    ∀ᶠ τ in levels,
    let S := ((painted τ J G).side (!b)).toFinset
    let V := ((painted τ I K).side b).toFinset
    let T := ((painted τ J G).side b).toFinset
    let H := w.x.family τ b
    let d := if east then z.hi else z.lo
    ∀ i : SiteEnd S V H, d.matches τ east i →
      ∀ upd : Updated T (discretize T H) H i,
        Cursor.Reusable τ east d upd ↔ value ≠ .nil ∧ Fixed.unchanged east upd := by
  filter_upwards [w.ordered,Fixed.side_triples I J K G b,flag] with τ order triples bit
  intro S V T H d i before upd
  obtain ⟨e,_⟩ := order
  rw [Fixed.reusable_iff e.fr.oldGP e.fr.oldDis triples e.fr.shrink before upd,
    (bit.2 i before).2 upd]
  by_cases nil : value = .nil <;> simp [nil]

theorem Work.Decides.equality (flag : w.Decides z east value)
    (kind : (if east then z.hi else z.lo).kind = .equality) :
    ∀ᶠ τ in levels,
    let S := ((painted τ J G).side (!b)).toFinset
    let T := ((painted τ J G).side b).toFinset
    let H := w.x.family τ b
    let d := if east then z.hi else z.lo
    (∃ a : SiteEnd S T H, d.matches τ east a) ↔ value ≠ .nil := by
  filter_upwards [w.ordered,Fixed.side_triples I J K G b,flag] with τ order triples bit
  intro S T H d
  obtain ⟨e,_⟩ := order
  obtain ⟨i,before,⟨upd⟩⟩ := bit.1
  rw [← Cursor.reusable_iff e.fr.oldGP e.fr.oldDis e.fr.gp e.fr.dis before upd,
    Fixed.equality_iff e.fr.oldGP e.fr.oldDis triples e.fr.shrink kind before upd,
    (bit.2 i before).2 upd]
  by_cases nil : value = .nil <;> simp [nil]

theorem Enclosed.equalities_pending (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (l : z.lo.kind = .equality) (r : z.hi.kind = .equality)
    (lo : w.Decides z false low) (hi : w.Decides z true high) :
    ∀ᶠ τ in levels,
    let S := ((painted τ J G).side (!b)).toFinset
    let T := ((painted τ J G).side b).toFinset
    let H := w.x.family τ b
    (z.keys = Candidate.keys z.inner ∧ low ≠ .nil ∧ high ≠ .nil) ↔
      ∃ job : Refine.Job S T H, job.z = z ∧ Refine.Pending w.data (!b) τ job ∧
        Refine.Straddles w.data (!b) τ t.heap job ∧
        RoofSite S T (discretize T H) H job.a.point.1 job.d.point.1 := by
  filter_upwards [a.reuse_iff,w.ordered,lo.equality l,hi.equality r] with τ valid order left right
  intro S T H
  obtain ⟨e,_⟩ := order
  obtain ⟨i,j,p,q,start,stop,_,ok,_⟩ := valid z mem
  rw [Cursor.reusable_iff e.fr.oldGP e.fr.oldDis e.fr.gp e.fr.dis start p,
    Cursor.reusable_iff e.fr.oldGP e.fr.oldDis e.fr.gp e.fr.dis stop q] at ok
  exact (and_congr_right fun _ => and_congr left.symm right.symm).trans ok

theorem Probe.Reading.equalities {y : Probe.TableMem} (table : Probe.Reading w y)
    (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (l : z.lo.kind = .equality) (r : z.hi.kind = .equality) :
    ∃ i : Fin 24, w.sites[i.val]? = some z ∧ ∀ᶠ τ in levels,
    let S := ((painted τ J G).side (!b)).toFinset
    let T := ((painted τ J G).side b).toFinset
    let H := w.x.family τ b
    (z.keys = Candidate.keys z.inner ∧ y.extra (Probe.pos false i) ≠ .nil ∧
        y.extra (Probe.pos true i) ≠ .nil) ↔
      ∃ job : Refine.Job S T H, job.z = z ∧ Refine.Pending w.data (!b) τ job ∧
        Refine.Straddles w.data (!b) τ t.heap job ∧
        RoofSite S T (discretize T H) H job.a.point.1 job.d.point.1 := by
  obtain ⟨i,slot,bits⟩ := table z mem
  exact ⟨i,slot,a.equalities_pending mem l r (bits false) (bits true)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
