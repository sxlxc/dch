module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Bracket
public import DCH.Merger.ReverseRayRead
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

open SplitterFast (fastSplitter)
open FingerTree24Mut (Step)
open Forward (columns)
variable {lo hi : Loc} {g : Heap} {z₀ : SiteData}
  {l d : BoundRec} {vs : List Loc} {handle : Word} {phi : ℕ}


open TwoPhaseEngine.Cursor (Marked Walk along Model Physical)
open Set
variable {u w : Loc} {n : ℕ}
local notation "outer" => UpperChain (discretize T H)
local notation "count" => DCH.Merger.closedColumns

variable {c e : ℝ} {u' w' : Loc}

def radius := 33

structure OpeningSpan (T : Finset Point) (H : Finset Shortcut) (l r c e : ℝ) (k : ℕ) : Prop where
  left : count (UpperChain (discretize T H)) l c ≤ 32
  right : count (UpperChain (discretize T H)) e r ≤ 32
  center : count (UpperChain (discretize T H)) c e ≤ k

theorem OpeningSpan.width {l r : ℝ} (zone : OpeningSpan T H l r c e k) :
    count outer l r ≤ 64 + k := by
  have := count_cut outer l c r
  have := count_cut outer c e r
  obtain ⟨left,right,center⟩ := zone
  omega

theorem OpeningSpan.charge (zone : OpeningSpan T H j.a.point.1 j.d.point.1 c e k) :
    allowance outer j ≤ 64 + k := by
  have low (a : SiteEnd S T H) : a.point.1 ≤ a.toRight.1 := by
    cases a with
    | equality => exact le_rfl
    | selected c => exact c.origin_mem.2
  have high (a : SiteEnd S T H) : a.toLeft.1 ≤ a.point.1 := by
    cases a with
    | equality => exact le_rfl
    | selected c => exact c.origin_mem.1
  exact (Historical.open_le_closed ..).trans
    ((count_sub outer (low j.a) (high j.d)).trans zone.width)

theorem OpeningSpan.distance (zone : OpeningSpan T H j.a.point.1 j.d.point.1 c e k)
    (l : Bracket τ T u u' c) (r : Bracket τ T w' w e)
    (west : ∃ v ∈ UpperChain T, v.1 ≤ j.a.point.1)
    (east : ∃ v ∈ UpperChain T, j.d.point.1 ≤ v.1) :
    Distance τ j u w radius :=
  ⟨west,east,lt_of_le_of_lt ((count_sub _ le_rfl l.col.1).trans zone.left) (by decide),
    lt_of_le_of_lt ((count_sub _ r.col.2 le_rfl).trans zone.right) (by decide)⟩

theorem Route.cover (route : Route x sd h radius u w lo hi) :
    ∀ᶠ τ in levels, ∀ {S T : Finset Point} {H : Finset Shortcut} {u' w' : Loc} {c e : ℝ} {k : ℕ}
      (j : Refine.Job S T H), Model x (!sd) τ T H →
      Ribbon.Surface x (!sd) h τ T H →
      Forward.Unique (x.lane (!sd)) → Bracket τ T u u' c → Bracket τ T w' w e →
      OpeningSpan T H j.a.point.1 j.d.point.1 c e k →
      (∃ v ∈ UpperChain T, v.1 ≤ j.a.point.1) → (∃ v ∈ UpperChain T, j.d.point.1 ≤ v.1) →
      Reach x sd τ j lo hi ∧ (columns (x.lane (!sd)) τ lo hi).length ≤ 204 + 2*k := by
  filter_upwards [route.span (by decide)] with τ reach
  intro S T H u' w' c e k j model surf inj left right zone west east
  refine ⟨(reach model surf inj j (zone.distance left right west east)).1,?_⟩
  have bound := (span_size surf inj route.start route.finish route.l route.r
    route.left route.right (by decide)).2.2
  have mid := bounded_middle model surf left right route.start route.finish
  have := zone.center
  unfold radius at bound
  omega

end DCH.Unified.Merger.PhysMergerFinal.Border
