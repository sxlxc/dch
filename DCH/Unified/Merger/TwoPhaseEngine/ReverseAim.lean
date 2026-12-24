module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPath
public import DCH.Unified.Merger.TwoPhaseEngine.BandFuel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase ColumnRay
open PerturbCmp Overlay Set Filter
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {c : PointCertificate S T H} {v : ColumnRay.Window} {l r : ColumnRay.Shot}
  {ls rs : List Loc} {lo hi : Line} {x : Data} {sd : Bool} {f h : Heap}

/-- The signs are simultaneous for every pivot that the splitter could
return, so no level has to be chosen after observing the rank. -/
theorem Wing.pivot_signs (xs ys : List Loc) :
    ∀ᶠ τ in levels, ∀ w ∈ xs, ∀ z ∈ ys, Exact.XSign true (Exact.point w) τ z := by
  induction xs with
  | nil => simp
  | cons w xs ih =>
    filter_upwards [Exact.slice_signs true (Exact.point w) ys,ih] with τ one tail
    intro u m
    rcases List.mem_cons.mp m with rfl|m
    · exact one.1
    exact tail _ m

/-- The cursor walk is bounded by the part of the clipped chain between
its actual starting column and the pivot, including both endpoints. -/
theorem Wing.cursor_budget (T : Finset Point) (H : Finset Shortcut) (a : Point) (p : ℝ) :
    Budget true T H a p (openColumns (UpperChain (discretize T H)) a.1 p + 2) := by
  let L := UpperChain (discretize T H)
  let work := L.filter fun z => decide (z.1 ∈ Icc a.1 p)
  have cover : Budget true T H a p work.toFinset.card := by
    apply budget_of_cover
    intro z m between
    have eq : ClippedChain T H = upperVertices (discretize T H) := by
      simp only [upperVertices,ClippedChain,discretize_exact]
    rw [eq] at m
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_upperChain.mpr m,decide_eq_true between⟩)
  have le := closed_open_columns L (upperChain_increasing _) a.1 p
  rw [DCH.Merger.closedColumns,List.countP_eq_length_filter] at le
  exact fun ys ord pts => (cover ys ord pts).trans (work.toFinset_card_le.trans le)

namespace Refine
def shotFuel (T : Finset Point) (H : Finset Shortcut) (a : Point) (c : PointCertificate S T H) :=
  Wing.rate * (openColumns (UpperChain (discretize T H)) a.1 c.origin.1 + 2) +
    openColumns (UpperChain T) c.left.1 c.right.1

theorem Aim.of_pinned {a : Loc} {loc : Point → Loc} {j : Job S T H}
    {i : ℕ} {n : i < j.state.rows.size} (fit : Fits j c i n)
    (roof : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (pin : PinnedLane x f (!sd)) (path : Wing.Path true T H τ f loc)
    (inv : ∀ p ∈ x.lane (!sd), loc (p.eval τ) = p)
    (mem : ∀ z ∈ ClippedChain T H, loc z ∈ x.lane (!sd))
    (signs : ∀ z ∈ x.lane (!sd), Exact.XSign true (Exact.point (l.bound true).vertex) τ z)
    (start : a ∈ x.lane (!sd)) (cursor : l.l = .ptr a.addr)
    (visible : a.eval τ ∈ ClippedChain T H) (west : (a.eval τ).1 ≤ c.origin.1)
    (slice : ∀ z ∈ v.all, z.eval τ ∈ UpperChain T)
    (tips : v.l ∈ x.lane (!sd) ∧ v.r ∈ x.lane (!sd))
    (edge : Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ))
    (br : Exact.Bracket τ v c.origin)
    (pair : Wing.ThroughPair x (!sd) τ f h c l r v ls rs lo hi) :
    Aim x (!sd) τ c h l r (shotFuel T H (a.eval τ) c) lo hi := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem start
  obtain ⟨_,rd,_,cache,_⟩ := pin.links _ _ _ eq
  have ready : (Exact.point (l.bound true).vertex).ready f := by
    rw [pair.left.pivot]
    exact ⟨pair.left.ca,pair.left.ca,pair.left.ca,pair.left.ca⟩
  refine ⟨loc,a.eval τ,v,f,f,ls,rs,
    openColumns (UpperChain (discretize T H)) (a.eval τ).1 c.origin.1 + 2,by rw [inv _ start];exact cursor,
    by rw [inv _ start];exact ⟨_,pair.inc _ _ rd,cache⟩,path,ready,fun _ m => signs _ (mem _ m),
    ?_,pair.inc,visible,?_,?_,edge,inv _ tips.1,inv _ tips.2,?_,tips.1,tips.2,pair,?_⟩
  · rw [pair.left.vertex]
    exact (discretize_innerSpan (T:=T) (H:=H) _).mp
      (roof.outerSpan _ ⟨fit.2.1.1.le,fit.2.2.1.le⟩)
  · rw [pair.left.vertex];exact west
  · rw [pair.left.vertex];exact Wing.cursor_budget T H _ _
  · rw [pair.left.vertex];exact br
  rw [shotFuel,Nat.mul_add C_slice (Wing.rate * _)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (show 0 < C_slice by unfold C_slice Scan.fee;omega))
    (Nat.mul_le_mul_left _ (pair.columns slice))

end Refine
end DCH.Unified.Merger.TwoPhaseEngine
