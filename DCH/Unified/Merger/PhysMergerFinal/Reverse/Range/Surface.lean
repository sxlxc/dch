module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Engine
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Live
import Mathlib.Tactic

/-! A cursor chain containing the visible original vertices. Virtual intersections do not require locator cells. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Range
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup
open Refine MergerCharges
open FingerTree24Mut (Step)
open SymbolicApply
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
variable {f g u o base h : Heap} {i n : ℕ} {r : TieBookWrapper.Row}
    {ptr stop next : Word} {s t : State} {low mid up : ℝ}
    {x : Data} {sd : Bool} {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
    {w : Loc} {loc : Point → Loc} {vs : List Loc} {z : Point}
    {j : Refine.Job S T H} {js : List (Refine.Job S T H)}

def visible (T : Finset Point) (H : Finset Shortcut) :=
  T.filter (fun z => z ∈ upperVertices T ∧ z ∈ ClippedChain T H)

theorem clear_mem : z ∈ upperVertices (visible T H) ↔
    z ∈ upperVertices T ∧ z ∈ ClippedChain T H := by
  constructor
  · intro m
    exact (Finset.mem_filter.mp (upperVertices_subset _ m)).2
  rintro ⟨v,m⟩
  have hit : z ∈ visible T H := Finset.mem_filter.mpr ⟨upperVertices_subset _ v,v,m⟩
  have sub : upperClosure (visible T H) ⊆ upperClosure T := upperClosure_mono
    (fun _ mem => (Finset.mem_filter.mp mem).1)
  exact ⟨subset_upperClosure _ hit,fun _ mu _ mv => v.2 (sub mu) (sub mv)⟩

theorem empty_chain (T : Finset Point) : ClippedChain T ∅ = upperVertices T := by
  simp [ClippedChain,upperVertices,clippedRegion]

theorem visible_chain : z ∈ ClippedChain (visible T H) ∅ ↔
    z ∈ upperVertices T ∧ z ∈ ClippedChain T H := by rw [empty_chain,clear_mem]

theorem visible_list : z ∈ UpperChain (discretize (visible T H) ∅) ↔
    z ∈ upperVertices T ∧ z ∈ ClippedChain T H := by
  rw [mem_upperChain,←visible_chain]
  simp only [ClippedChain,upperVertices,discretize_exact]

theorem visible_volume (T : Finset Point) (H : Finset Shortcut) (a b : ℝ) :
    Index.volume (visible T H) ∅ a b ≤ Index.volume T H a b := by
  rw [Index.volume,Index.volume,openColumns,openColumns,List.countP_eq_length_filter,
    List.countP_eq_length_filter]
  refine List.Nodup.length_le_of_subset (List.Nodup.filter _ ?_) ?_
  · exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
  intro z m
  obtain ⟨hit,between⟩ := List.mem_filter.mp m
  have mz := (visible_list.mp hit).2
  refine List.mem_filter.mpr ⟨mem_upperChain.mpr ?_,between⟩
  simpa only [ClippedChain,upperVertices,discretize_exact] using mz

open Wing
variable {v : Loc}

theorem vertex (surf : ClippedSurface x sd f τ T H) (mv : v ∈ x.lane sd) :
    v.eval τ ∈ upperVertices T :=
  mem_upperChain.mp (surf.lane.chain.order ▸ List.mem_map_of_mem mv)

theorem clear (surf : ClippedSurface x sd f τ T H) (mv : v ∈ x.lane sd) :
    v.eval τ ∈ ClippedChain (visible T H) ∅ ↔ v.shortcut = none := by
  rw [visible_chain,surf.clear_iff mv,and_iff_right (vertex surf mv)]

theorem locate (surf : ClippedSurface x sd f τ T H) (m : z ∈ upperVertices T) :
    ∃ v ∈ x.lane sd, v.eval τ = z := by
  rw [←mem_upperChain,←surf.lane.chain.order] at m
  exact List.mem_map.mp m

theorem guards (surf : ClippedSurface x sd f τ T H) (mv : v ∈ x.lane sd)
    (ne : v.shortcut ≠ none) :
    ∃ k ∈ x.cuts sd, v.shortcut = some k.addr := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp ne
  obtain ⟨k,mk,rfl⟩ := surf.lane.pin.owner v mv i hi
  exact ⟨_,mk,hi⟩

theorem interior (surf : ClippedSurface x sd f τ T H) (dom : InnerSpan (UpperChain T) low) :
    InnerSpan (UpperChain (visible T H)) low := by
  have bounds {z : Point} (mz : z ∈ UpperChain T) :
      (∃ l ∈ UpperChain (visible T H), l.1 ≤ z.1) ∧
      (∃ r ∈ UpperChain (visible T H), z.1 ≤ r.1) := by
    obtain ⟨v,mv,rfl⟩ := locate surf (mem_upperChain.mp mz)
    by_cases cl : v.shortcut = none
    · have n := mem_upperChain.mpr (clear_mem.mpr ⟨vertex surf mv,(surf.clear_iff mv).mpr cl⟩)
      exact ⟨⟨_,n,le_rfl⟩,⟨_,n,le_rfl⟩⟩
    obtain ⟨k,mk,own⟩ := guards surf mv cl
    obtain ⟨a,b,br,scope,_⟩ := surf.guards k mk
    obtain ⟨l,r⟩ := (scope _ mv).mp own
    exact ⟨⟨_,mem_upperChain.mpr (clear_mem.mpr ⟨vertex surf br.left,(surf.clear_iff br.left).mpr
      br.clearLeft⟩),l.le⟩,⟨_,mem_upperChain.mpr (clear_mem.mpr ⟨vertex surf br.right,
      (surf.clear_iff br.right).mpr br.clearRight⟩),r.le⟩⟩
  obtain ⟨⟨_,l,ll⟩,_,r,rr⟩ := dom
  obtain ⟨_,m₁,le⟩ := (bounds l).1
  obtain ⟨_,m₂,ge⟩ := (bounds r).2
  exact ⟨⟨_,m₁,le.trans_lt ll⟩,⟨_,m₂,rr.trans_le ge⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Range
