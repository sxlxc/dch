module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Across
import Mathlib.Tactic

/-! Bracket a query between representative vertices, allowing arbitrary virtual shortcut intersections in the gap. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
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

open Wing DisjointCoreCreate.Bridge
variable {l a b : Loc}
theorem window (surf : Ribbon.Surface x sd f τ T H) (fallback : Loc)
    (dom : InnerSpan (UpperChain T) z.1) :
    ∃ v : ColumnRay.Window, v.all ⊆ x.lane sd ∧
      Adjacent (ClippedChain (Ribbon.reps x sd τ) ∅) (v.l.eval τ) (v.r.eval τ) ∧ Exact.Bracket τ v z := by
  obtain ⟨loc,_,mem,ways⟩ := surf.road fallback
  have path := ways true
  let U := Ribbon.reps x sd τ
  let raw := UpperChain U
  let vs := raw.map loc
  have clipped : ClippedChain (Ribbon.reps x sd τ) ∅ = upperVertices U := by
    simp [U,ClippedChain,upperVertices,clippedRegion]
  have cover (z) (m : z ∈ raw) : z ∈ ClippedChain (Ribbon.reps x sd τ) ∅ := by
    rw [clipped];exact mem_upperChain.mp m
  have eq : vs.map (Loc.eval τ) = raw := by
    rw [show vs = raw.map loc from rfl,List.map_map]
    exact List.map_congr_left (g:=id) (fun z m => path.eval _ (cover z m)) |>.trans (List.map_id _)
  have sorted := upperChain_increasing U
  change raw.Pairwise _ at sorted
  rw [←eq,List.pairwise_map] at sorted
  obtain ⟨⟨p,mp,lt⟩,d,md,gt⟩ := surf.inner dom
  have span : Exact.Spans vs τ z :=
    ⟨⟨loc p,List.mem_map_of_mem mp,by rw [path.eval _ (cover _ mp)];exact lt.le⟩,
      loc d,List.mem_map_of_mem md,by rw [path.eval _ (cover _ md)];exact gt⟩
  obtain ⟨v,all,br⟩ := Exact.bracket_exists sorted span
  refine ⟨v,?_,?_,br⟩
  · rw [all]
    intro z mz
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mz
    exact mem _ (cover _ ma)
  have shape : UpperChain U = v.before.map (Loc.eval τ) ++
      v.l.eval τ :: v.r.eval τ :: v.after_.map (Loc.eval τ) := by
    change raw = _
    rw [←eq,←all]
    simp [Window.all,ColumnRay.Window.left,ColumnRay.Window.right]
  rw [clipped]
  apply SourceFace.adjacent (e:=⟨v.l.eval τ,v.r.eval τ⟩) _ (br.left.trans_lt br.right)
  rw [shape,edges_append];exact List.mem_append_right _ List.mem_cons_self


theorem wings (surf : Ribbon.Surface x sd f τ T H) (fallback : Loc)
    (dom : InnerSpan (UpperChain T) z.1) :
    ∃ v : ColumnRay.Window, Wings (x.lane sd) v ∧ v.l ∈ x.lane sd ∧ v.r ∈ x.lane sd ∧
      Adjacent (ClippedChain (Ribbon.reps x sd τ) ∅) (v.l.eval τ) (v.r.eval τ) ∧
      Exact.Bracket τ v z := by
  obtain ⟨v,m,adj,br⟩ := window surf fallback dom
  have ml : v.l ∈ x.lane sd := m (by simp [Window.all,ColumnRay.Window.left])
  have mr : v.r ∈ x.lane sd := m (by simp [Window.all,ColumnRay.Window.right])
  obtain ⟨mid,pre,post,eq,_⟩ := surf.lane.pin.between surf.lane.chain ml mr adj.2.2.1
  let u : ColumnRay.Window := ⟨pre,v.l,v.r,post⟩
  have shape : x.lane sd = u.left ++ mid ++ u.right := by
    simpa [u,ColumnRay.Window.left,ColumnRay.Window.right] using eq
  have incl : u.all.Sublist (x.lane sd) := by
    rw [shape,List.append_assoc]
    exact (List.Sublist.refl u.left).append (List.sublist_append_right _ _)
  have sorted := upperChain_increasing T
  rw [←surf.lane.chain.order,List.pairwise_map] at sorted
  exact ⟨u,⟨mid,shape⟩,ml,mr,adj,sorted.sublist incl,br.left,br.right⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
