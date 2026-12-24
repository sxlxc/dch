module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Bridge
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedShoot
import Mathlib.Tactic

/-! The running ray is strictly under every passed corner beyond its origin. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

open FingerTree24Mut
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {back : Bool} {cert : PointCertificate S T H} {j₀ : ColumnRay.Shot}
  {P Q : Point} {s t : State} {r r' : Fin 32}

def axis (back : Bool) (u : ℝ) := if back then -u else u

def Below (back : Bool) (cert : PointCertificate S T H) (τ : Params) (j : ColumnRay.Shot)
    (P : Point) :=
  axis back cert.origin.1 ≤ axis back P.1 →
    lineYAt (j.line.a.eval τ) (j.line.b.eval τ) P.1 < P.2

def Reach (back : Bool) (cert : PointCertificate S T H) (τ : Params) (j : ColumnRay.Shot)
    (P : Point) :=
  axis back cert.origin.1 ≤ axis back P.1 ∧
    P.2 ≤ lineYAt (j.line.a.eval τ) (j.line.b.eval τ) P.1

def Across (back : Bool) (T : Finset Point) (H : Finset Shortcut)
    (A B P Q : Point) :=
  if back then Face T H A B Q P else Face T H A B P Q

theorem extreme_height (P : Point) (m : P ∈ ClippedChain T H) :
    roof (UpperChain (discretize T H)) P.1 = P.2 := by
  apply Eq.symm
  exact RoofSite.vertex_height (by simpa only [ClippedChain,upperVertices,discretize_exact] using m)

theorem extreme_span (P : Point) (m : P ∈ ClippedChain T H) :
    Spans (UpperChain T) P.1 :=
  (closure_iff_roof.mp (mem_clippedRegion.mp m.1).1).1

theorem Across.contact (p : Setup x sd τ f cert j₀ back)
    (ord : (a.eval τ).1 < (b.eval τ).1)
    (face : Across back T H (a.eval τ) (b.eval τ) P Q)
    (under : Below back cert τ j₀ P) (hit : Reach back cert τ j₀ Q) :
    Scan.Contact τ (if back then cert.left else cert.right) a (some b) j₀.line := by
  have origin := origin_above p.edge p.origin
  cases back <;> simp only [Across,Below,Reach,axis,Bool.false_eq_true,↓reduceIte,neg_le_neg_iff] at face under hit ⊢
  · let r := max P.1 cert.origin.1
    have start : lineYAt (j₀.line.a.eval τ) (j₀.line.b.eval τ) r <
        roof (UpperChain (discretize T H)) r := by
      rcases le_total P.1 cert.origin.1 with l|l
      · simpa only [r,max_eq_right l] using origin
      rw [show r = P.1 from max_eq_left l,extreme_height _ face.left]
      exact under l
    have lt : r < Q.1 := lt_of_le_of_ne (max_le face.width hit.1) (by
      intro e; rw [e,extreme_height _ face.right] at start;exact start.not_ge hit.2)
    have span : Spans (UpperChain T) r := by
      obtain ⟨l,m,le⟩ := (extreme_span _ face.left).1
      obtain ⟨u,n,ge⟩ := (extreme_span _ face.right).2
      exact ⟨⟨_,m,le.trans (le_max_left ..)⟩,_,n,lt.le.trans ge⟩
    exact exit_segment (back:=false) p.edge p.origin lt span (extreme_span _ face.right)
      (le_max_right ..) ord (fun z hz => face.height _ ⟨(le_max_left ..).trans hz.1,hz.2⟩)
      ⟨start,by rw [extreme_height _ face.right];exact hit.2⟩
  let r := min P.1 cert.origin.1
  have start : lineYAt (j₀.line.a.eval τ) (j₀.line.b.eval τ) r <
      roof (UpperChain (discretize T H)) r := by
    rcases le_total cert.origin.1 P.1 with l|l
    · simpa only [r,min_eq_right l] using origin
    rw [show r = P.1 from min_eq_left l,extreme_height _ face.right]
    exact under l
  have lt : Q.1 < r := lt_of_le_of_ne (le_min face.width hit.1) (by
    intro e; rw [←e,extreme_height _ face.left] at start;exact start.not_ge hit.2)
  have span : Spans (UpperChain T) r := by
    obtain ⟨l,m,le⟩ := (extreme_span _ face.left).1
    obtain ⟨u,n,ge⟩ := (extreme_span _ face.right).2
    exact ⟨⟨_,m,le.trans lt.le⟩,_,n,(min_le_left ..).trans ge⟩
  exact exit_segment (back:=true) p.edge p.origin lt (extreme_span _ face.left) span
    (min_le_right ..) ord (fun z hz => face.height _ ⟨hz.1,hz.2.trans (min_le_left ..)⟩)
    ⟨by rw [extreme_height _ face.left];exact hit.2,start⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
