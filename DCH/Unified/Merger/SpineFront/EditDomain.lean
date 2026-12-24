module
public import DCH.Unified.Merger.SpineFront.EmitBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
variable {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
open Crossing Sweep
variable {k : Heap} {ws : Port → Word}
  (log : StageLog x root lo a.pivot hi flip tab ws dst k (ids rows))

def cutLoss (gone : Finset Cut) := gone.biUnion fun c => c.ids.toFinset

theorem DroppedCut.domain {gone : Finset Cut} (step : DroppedCut root x b gone ext dst)
    (i : ℕ) : i ∈ dst ↔ i ∈ ext ∧ i ∉ cutLoss gone := by
  rcases step with ⟨rfl,rfl⟩|⟨c,pre,tail,_,rfl,rfl⟩
  · simp [cutLoss]
  have eq : (bypassCut ext root b (pre.map Cut.addr).getLast? (tail.map Cut.addr).head?).keys =
      ext.keys := by unfold bypassCut;split <;> exact updField_keys ..
  simp only [CutList.drop,unlinkedCut,erasedHead,Finmap.keys_erase,←Finmap.mem_keys,
    updField_keys,eq]
  simp [cutLoss,Cut.ids];tauto

def pivotLoss (a : Anchors) (flip : Bool) (tab : IncidentTable) : Finset ℕ :=
  if flip then ∅ else {a.pivot.addr,a.pivot.cache,a.pivot.node,(tab a.pivot).addr}

include post live ov change
theorem PostSlab.edit_domain (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ newKeys : Finset ℕ, newKeys.card = (if flip then 0 else 4*xs.length) ∧
      Disjoint newKeys ext.keys ∧
      ∀ i, i ∈ dst ↔ i ∈ newKeys ∨
        i ∈ ext ∧ i ∉ cutLoss (obsolete x b a lo hi flip xs) ∧ i ∉ pivotLoss a flip tab := by
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨patch,k,idx,e,_,step,dis,cells,rfl,fresh,ready,ends⟩ := change
    have fresh : Disjoint patch.keys ext.keys := by
      -- The packet was allocated before releasing the center cut.
      exact rows_disjoint_iff_keys.mp fresh
    refine ⟨patch.keys,ready.size,fresh,fun i => ?_⟩
    have eq := post.idx_addr step cells live ov
    rw [←Finmap.mem_keys,Passage.complete_keys,spliced,linked_keys,Finmap.mem_keys]
    simp only [Finmap.mem_union,stripped,Anchors.rest,Finmap.mem_erase,eq,step.domain,
      Finmap.mem_keys]
    simp [pivotLoss];tauto
  rw [ite_eq_left rfl] at change
  rw [(post.plan edit).side] at change
  obtain ⟨_,_,_,g,rd,_,drop,rfl⟩ := change
  refine ⟨∅,rfl,by simp,fun i => ?_⟩
  rw [←Finmap.mem_keys,Passage.complete_keys,Finmap.mem_keys,drop.domain,
    ←Finmap.mem_keys,lowered,rd.keys,Finmap.mem_keys]
  simp [pivotLoss]

end DCH.Unified.Merger.SpineFront
