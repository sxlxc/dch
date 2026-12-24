module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Slope
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


theorem flanks (opp : Contact.Opposite S T T) (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (pos : Above (discretize T H) j) (lt : j.a.point.1 < j.d.point.1) :
    Refine.Flanks j := by
  have raw := raw_above model pos
  unfold Refine.Flanks
  constructor
  · cases eq : j.a with
    | selected p => exact .inl p.rays.vertex
    | equality e =>
      right
      have same : j.a.point.1 = e.point.1 := by rw [eq];rfl
      have mem := show e.point.1 ∈ Icc j.a.point.1 j.d.point.1 by rw [←same];exact ⟨le_rfl,lt.le⟩
      obtain ⟨l,r,low,high,order⟩ := affine_window opp (Contact.raw_height cuts model e mem)
        ((discretize_innerSpan _).mp (model.outerSpan _ mem))
      rw [same] at lt raw
      obtain ⟨y,hy,ry⟩ := exists_between (lt_min high lt)
      have hi := lt_min_iff.mp ry
      refine ⟨l,low,?_⟩
      intro x hx
      have repr := order x hx y ⟨hy,hi.1⟩
      have pos := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr (raw y ⟨hy,hi.2⟩))
      erw [repr] at pos
      exact sub_pos.mp (pos_of_mul_pos_right pos (sub_pos.mpr hy).le)
  cases eq : j.d with
  | selected p => exact .inl p.rays.vertex
  | equality e =>
    right
    have same : j.d.point.1 = e.point.1 := by rw [eq];rfl
    have mem := show e.point.1 ∈ Icc j.a.point.1 j.d.point.1 by rw [←same];exact ⟨lt.le,le_rfl⟩
    obtain ⟨l,r,low,high,order⟩ := affine_window opp (Contact.raw_height cuts model e mem)
      ((discretize_innerSpan _).mp (model.outerSpan _ mem))
    rw [same] at lt raw
    obtain ⟨x,hx,xl⟩ := exists_between (max_lt low lt)
    have lo := max_lt_iff.mp hx
    refine ⟨r,high,?_⟩
    intro y hy
    have repr := order x ⟨lo.1,xl⟩ y hy
    have neg := mul_neg_of_pos_of_neg (sub_pos.mpr hy.1) (sub_neg.mpr (raw x ⟨lo.2,xl⟩))
    erw [←repr] at neg
    exact sub_neg.mp (neg_of_mul_neg_right neg (sub_pos.mpr xl).le)

end DCH.Unified.Merger.PhysMergerFinal.Border
