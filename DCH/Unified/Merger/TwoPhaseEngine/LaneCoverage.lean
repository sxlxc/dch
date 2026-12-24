module
public import DCH.Unified.Merger.TwoPhaseEngine.Domain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}

open ColumnRay Set
variable {S T V U : Finset Point} {H L : Finset Shortcut} {t : State} {lo hi : ℝ}

/-- The sign on the actual edited chain gives the same inversion bit as
the discretized roof used by Historical.Pass. -/
theorem Inversion.historical (i : SiteEnd S V L) (sign : Inversion t i.point T)
    (arr : ColumnArray (UpperChain U)) (model : RoofSite S T U H lo hi)
    (range : i.point.1 ∈ Icc lo hi) (valid : arr.Valid i.point.1)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (span : InnerSpan (UpperChain T) i.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) L) :
    ∃ a : Updated T U H i, a.current.inversions = (if bankRegs t 14 = .nil then 1 else 0) ∧
      a.current.inversions = (if (arr.align i.point.1).2.2.1.2 < i.point.2 then 1 else 0) := by
  have same : i.point ∈ upperClosure U ↔ i.point ∈ upperClosure T := by
    rw [model.clipped]
    exact (clipped_classification cuts (endpoint_inner i)).1
  obtain ⟨⟨x,m,l⟩,y,n,r⟩ := span
  have full : Spans (UpperChain T) i.point.1 :=
    ⟨⟨x,m,l.le⟩,y,n,r.le⟩
  rw [closure_iff_roof,closure_iff_roof,and_iff_right (model.span range),and_iff_right full] at same
  have on := arr.vertical_on (upperChain_increasing U) valid (model.span range)
  have roofEq := ((graph_roof (upperChain_increasing U) _).mp on).2
  rw [arr.vertical_x] at roofEq
  have bit : bankRegs t 14 = .nil ↔ (arr.vertical i.point.1).2 < i.point.2 := by
    rw [sign.1,roofEq,←not_le,←not_le,same]
  obtain ⟨a,compare⟩ := Updated.fresh i arr model range valid shrink
  exact ⟨a,by simpa only [bit] using compare,compare⟩

theorem Slab.laneSpan (a : Slab τ scan) (z : Point)
    (mem : z.1 ∈ Icc a.w.faces.p.point.1 a.w.faces.q.point.1) :
    Exact.Spans (scan.data.lane b) τ z := by
  obtain ⟨⟨x,m,l⟩,y,n,r⟩ := (a.fr.domain _ mem).2
  rw [←(a.chains b).order] at m n
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n
  exact ⟨⟨u,mu,l.le⟩,v,mv,r⟩

variable {scan : ReachableScan D r I J K G u b flip p xs f s}

/-- A two-node slice of the full lane suffices once its cursor is known.
This statement does not charge or implement the search for that cursor. -/
theorem UnifiedInput.coveringPair (e : UnifiedInput τ scan) (legal : J.Legal)
    (z : Point) (mem : z.1 ∈ Set.Icc e.w.faces.p.point.1 e.w.faces.q.point.1) :
    ∃ pre l r post, scan.data.lane b = pre ++ [l,r] ++ post ∧
      Exact.Bracket τ ⟨[],l,r,[]⟩ z ∧
      TaggedBuild.Built (TaggedBuild.start e.state [l,r] post) [l,r] := by
  have ord := upperChain_increasing ((painted τ J G).side b).toFinset
  rw [←(e.chains b).order,List.pairwise_map] at ord
  obtain ⟨v,eq,br⟩ := Exact.bracket_exists ord (e.toSlab.laneSpan z mem)
  change v.all = scan.data.lane b at eq
  have cut : scan.data.lane b = v.before ++ [v.l,v.r] ++ v.after_ := by
    simp [←eq,ColumnRay.Window.all,ColumnRay.Window.left,ColumnRay.Window.right]
  obtain ⟨_,path⟩ := e.outside.tagged e.split b
  have lt := br.left.trans_lt br.right
  exact ⟨_,_,_,_,cut,⟨by simp [ColumnRay.Window.all,ColumnRay.Window.left,
    ColumnRay.Window.right,lt],br.left,br.right⟩,TaggedBuild.slice_runs legal
      (e.outside.lanes b).1 path cut⟩

end DCH.Unified.Merger.TwoPhaseEngine
