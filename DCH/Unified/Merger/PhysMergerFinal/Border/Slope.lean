module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Uniform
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


variable {e : EdgeEquality S T H} {α β : ℝ}

theorem raw_above (model : RoofSite S T (discretize T H) H α β)
    (pos : ∀ t ∈ Ioo α β, roof (UpperChain S) t < roof (UpperChain (discretize T H)) t) :
    Refine.Inversion T S α β := by
  intro t m
  let y : Point := (t,roof (UpperChain S) t)
  have inner : y ∈ interior (upperClosure (discretize T H)) :=
    interior_iff_roof.mpr ⟨model.outerSpan _ ⟨m.1.le,m.2.le⟩,pos t m⟩
  rw [model.clipped] at inner
  have inc : clippedRegion (upperClosure T) H ⊆ upperClosure T := fun _ m => m.1
  exact (interior_iff_roof.mp (interior_mono inc inner)).2

private theorem opposite_sides (a b c d : Point) (p q y : ℝ)
    (meet : edgeHeight a b y = edgeHeight c d y) :
    (y-p)*(edgeHeight a b q - edgeHeight c d q) =
      (q-y)*(edgeHeight c d p - edgeHeight a b p) := by
  have id : (y-p)*(edgeHeight a b q - edgeHeight c d q) =
      (q-y)*(edgeHeight c d p - edgeHeight a b p) +
      (q-p)*(edgeHeight a b y - edgeHeight c d y) := by
    unfold edgeHeight
    ring
  rwa [meet,sub_self,mul_zero,add_zero] at id

theorem affine_window (opp : Contact.Opposite S T T)
    (height : e.point.2 = roof (UpperChain T) e.point.1)
    (span : InnerSpan (UpperChain T) e.point.1) :
    ∃ l r : ℝ, l < e.point.1 ∧ e.point.1 < r ∧
      ∀ x ∈ Ioo l e.point.1, ∀ y ∈ Ioo e.point.1 r,
        (e.point.1-x)*(roof (UpperChain T) y - roof (UpperChain S) y) =
          (y-e.point.1)*(roof (UpperChain S) x - roof (UpperChain T) x) := by
  obtain ⟨⟨l,ml,ll⟩,r,mr,rr⟩ := span
  obtain ⟨u,v,edge,_,_,low,high⟩ := exists_adjacent_transition
    (mem_upperChain.mp ml) (mem_upperChain.mp mr) (ll.trans rr)
    (fun z => z.1 ≤ e.point.1) (fun z => e.point.1 < z.1) ll.le rr.not_ge
    (fun _ _ _ => le_or_gt _ _)
  have lt := lt_of_le_of_ne low (opp.miss e height _ edge.1)
  have meet := height.symm.trans e.height
  rw [edge_roof edge ⟨low,high.le⟩,edge_roof e.edge ⟨e.column.1.le,e.column.2.le⟩] at meet
  refine ⟨_,_,max_lt lt e.column.1,lt_min high e.column.2,?_⟩
  rintro x ⟨hx,xl⟩ y ⟨yl,hy⟩
  rw [max_lt_iff] at hx
  rw [lt_min_iff] at hy
  rw [edge_roof edge ⟨hx.1.le,(xl.trans high).le⟩,
    edge_roof e.edge ⟨hx.2.le,(xl.trans e.column.2).le⟩,
    edge_roof edge ⟨(lt.trans yl).le,hy.1.le⟩,
    edge_roof e.edge ⟨(e.column.1.trans yl).le,hy.2.le⟩]
  exact opposite_sides _ _ _ _ _ _ _ meet

end DCH.Unified.Merger.PhysMergerFinal.Border
