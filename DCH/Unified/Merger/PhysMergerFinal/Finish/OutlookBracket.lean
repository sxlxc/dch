module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookOwners
import Mathlib.Tactic

/-! A restored live chord has a fixed bracket on the new raw lane. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open SpineCore.Init TwoPhaseEngine Overlay Historical PhysMergerStep Set

namespace Outlook
open DisjointCoreCreate Relabel
open Excursion (release)
open Shorten (Assessed Tried Place action reviseSide revise revised move)
variable {d e : Bool} {ls rs bank : Tip.Register} {c z : Cut} {x : Data} {i : ℕ}
  {v w : Loc} {k g g' : Heap} {lo hi t : Tip.Scratch}
local notation "F" => loc (Excursion.tags ls rs)

theorem bracket {tgt : Params → Inputs}
    (stable : ∀ᶠ τ in levels,
      (x.lane d).map (Loc.eval τ) = UpperChain ((tgt τ).side d).toFinset ∧
      CutFacts x (tgt τ) τ d ∧ OwnersAt x d τ)
    (ends : Chords x d) (mc : c ∈ x.cuts d) :
    ∃ v w, DisjointCore.Bracket (x.lane d) c v w := by
  obtain ⟨left,right⟩ := ends c mc
  obtain ⟨v,mv,ev⟩ := List.mem_map.mp left
  obtain ⟨w,mw,ew⟩ := List.mem_map.mp right
  have run : ∀ᶠ τ in levels, (x.lane d).Pairwise (fun v w => (v.eval τ).1 < (w.eval τ).1) ∧
      ∀ u ∈ x.lane d, u.shortcut = some c.addr ↔
        (u.eval τ).1 ∈ Ioo (v.eval τ).1 (w.eval τ).1 := by
    filter_upwards [stable] with τ h
    obtain ⟨chain,facts,own⟩ := h
    have ord := upperChain_increasing ((tgt τ).side d).toFinset
    rw [←chain,List.pairwise_map] at ord
    refine ⟨ord,?_⟩
    let k : Shortcut := ⟨c.left.eval τ,c.right.eval τ,facts.valid c mc⟩
    have eq : c.symbolic.evalOption τ = some k := SymbolicCreate.SymShortcut.evalOption_eq_some rfl rfl
    have upper (p : Loc) (m : p ∈ x.lane d) : p.eval τ ∈ upperVertices ((tgt τ).side d).toFinset := by
      rw [←mem_upperChain,←chain]
      exact List.mem_map_of_mem m
    have l : k.left = v.eval τ := by change c.left.eval τ = _;rw [Loc.eval,Loc.eval,ev]
    have r : k.right = w.eval τ := by change c.right.eval τ = _;rw [Loc.eval,Loc.eval,ew]
    intro z mz
    rw [own z mz c mc,←l,←r,←strict_iff_inside (by rw [l];exact upper _ mv)
      (by rw [r];exact upper _ mw) (upper _ mz)]
    simp [eq]
  obtain ⟨τ,⟨_,pos⟩,chain,facts,own⟩ := (run.and stable).exists
  refine ⟨v,w,mv,mw,fun h => (lt_irrefl _) ((pos v mv).mp h).1,
    fun h => (lt_irrefl _) ((pos w mw).mp h).2,fun _ => ev,fun _ => ew,?_,run⟩
  let k : Shortcut := ⟨c.left.eval τ,c.right.eval τ,facts.valid c mc⟩
  have eq : c.symbolic.evalOption τ = some k := SymbolicCreate.SymShortcut.evalOption_eq_some rfl rfl
  have live : k ∈ x.family τ d := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,eq⟩)
  obtain ⟨u,vertex,high⟩ := (facts.active k live).1
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (chain.symm ▸ mem_upperChain.mpr vertex :
    u ∈ (x.lane d).map (Loc.eval τ))
  exact ⟨z,mz,(own z mz c mc).mpr ⟨k,eq,high⟩⟩

theorem marks_of (legal : J.Legal) (src : ∀ d, (x.lane d).map Loc.point = source J G d)
    (facts : ∀ᶠ τ in levels, ∀ d, CutFacts x (painted τ J G) τ d)
    (chords : ∀ d, Chords x d)
    (stable : ∀ᶠ τ in levels, ∀ d,
      (x.lane d).map (Loc.eval τ) = (painted τ J G).side d ∧ OwnersAt x d τ ∧ TargetsAt x d) :
    Marks x := by
  obtain ⟨τ,at_⟩ := stable.exists
  refine ⟨fun d => (at_ d).2.2,stable.mono (fun _ h d => (h d).2.1),?_,?_⟩
  · intro d c mc
    apply bracket (tgt:=fun τ => painted τ J G) _ (chords d) mc
    filter_upwards [facts,stable,TieBookWrapper.padded legal G] with τ f st pad
    exact ⟨(st d).1.trans (pad.legal.side_canonical d),f d,(st d).2.1⟩
  intro d c mc
  obtain ⟨l,r⟩ := chords d c mc
  rw [src] at l r
  exact ⟨wellFormedTag_of_mem_activePool (CutList.active_source (Finset.Subset.refl _) l),
    wellFormedTag_of_mem_activePool (CutList.active_source (Finset.Subset.refl _) r)⟩

end Outlook
end DCH.Unified.Merger.PhysMergerFinal.Finish
