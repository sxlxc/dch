module
public import DCH.Unified.Merger.TwoPhaseEngine.RayStarts
public import DCH.Unified.Merger.TwoPhaseEngine.RouteMaintenance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Direct DisjointCoreTwoPhase.Scan
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {v u : Loc} {pre us : List Loc}

open Filter SymbolicApply

def FrameSigns (f : Heap) (x : Data) (sd : Bool) (τ : Params) :=
  ∀ d, Refine.Ends f d → Accurate x sd τ d

/-- Quantify over address pairs in the old heap. Allocating new line
descriptors therefore requires no change to the perturbation level. -/
theorem frame_signs (f : Heap) (x : Data) (sd : Bool) :
    ∀ᶠ τ in levels, FrameSigns f x sd τ := by
  have all : ∀ᶠ τ in levels, ∀ i j : ↥f.keys, ∀ d : Line, Refine.Ends f d →
      d.a.cache = i.val → d.b.cache = j.val → Accurate x sd τ d := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases named : ∃ d : Line, Refine.Ends f d ∧ d.a.cache = i.val ∧ d.b.cache = j.val
    · obtain ⟨d,ends,l,r⟩ := named
      have signs : ∀ᶠ τ in levels, ∀ w ∈ x.lane sd, CorrectSign τ d w := by
        apply (eventually_all_finite (x.lane sd).finite_toSet).mpr
        intro w _
        filter_upwards [decidePred_sound polyOrient ![d.a.point,d.b.point,w.point]] with τ ok
        simpa [CorrectSign,Loc.eval,eval_polyOrient] using ok
      filter_upwards [signs] with τ ok
      intro e ep le re w mw
      obtain ⟨y,my,ey⟩ := List.mem_map.mp mw
      have a := Scan.cache_eq (Refine.cache_tag ends.1)
        (v:=e.a.point) (by rw [l,←le];exact Refine.cache_tag ep.1)
      have b := Scan.cache_eq (Refine.cache_tag ends.2)
        (v:=e.b.point) (by rw [r,←re];exact Refine.cache_tag ep.2)
      simpa only [CorrectSign,Loc.eval,a,b,ey] using ok _ my
    exact Eventually.of_forall fun _ d ends l r => (named ⟨d,ends,l,r⟩).elim
  filter_upwards [all] with τ ok
  intro d ends
  have mem {w : Loc} (m : Access.Cache f w) : w.cache ∈ f.keys := by
    obtain ⟨_,rd,_⟩ := m
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  exact ok ⟨_,mem ends.1⟩ ⟨_,mem ends.2⟩ d ends rfl rfl

end DCH.Unified.Merger.TwoPhaseEngine.Wing
