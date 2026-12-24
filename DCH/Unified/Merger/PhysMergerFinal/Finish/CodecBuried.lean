module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecStable
import Mathlib.Tactic

/-! At a deep pivot the three owners agree. No cut is retired or repointed,
and no defining vertex can be the pivot. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

theorem Buried.obsolete (buried : Buried lo a.pivot hi) :
    SpineFront.obsolete x b a lo hi flip pkt = ∅ := by
  ext c
  simp [SpineFront.obsolete,removal,Needed,buried.left]

theorem Buried.repaired (buried : Buried lo a.pivot hi) :
    SpineFront.repaired h lo a.pivot hi vs = h := by
  simp [SpineFront.repaired,retarget,guardTarget,buried.left,buried.right]

theorem Buried.retained (buried : Buried lo a.pivot hi)
    (model : Forecast x y I J K G b flip a lo hi pkt vs) (d) :
    (y.cuts d).map (fun c => (c.addr,c.left,c.right)) =
      (x.cuts d).map (fun c => (c.addr,c.left,c.right)) := by
  rw [model.retained,buried.obsolete]
  by_cases eq : d = b <;> simp [retainedCuts,eq]

theorem Buried.cut (buried : Buried lo a.pivot hi)
    (model : Forecast x y I J K G b flip a lo hi pkt vs) (mem : c ∈ x.cuts d) :
    ∃ z ∈ y.cuts d, z.addr = c.addr ∧ z.left = c.left ∧ z.right = c.right := by
  have hit := List.mem_map_of_mem (f:=fun c : Cut => (c.addr,c.left,c.right)) mem
  rw [←buried.retained model] at hit
  simpa using hit

theorem Buried.family (buried : Buried lo a.pivot hi)
    (model : Forecast x y I J K G b flip a lo hi pkt vs) (τ : Params) (d : Bool) :
    y.family τ d = x.family τ d := by
  ext w
  constructor
  · intro m
    obtain ⟨c,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
    obtain ⟨z,mz,_,left,right⟩ := model.cuts _ _ mc
    change c.symbolic.evalOption τ = some w at ev
    rw [Cut.symbolic,left,right] at ev
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,(retained_mem.mp mz).1,ev⟩)
  intro m
  obtain ⟨_,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
  obtain ⟨z,mz,_,left,right⟩ := buried.cut model mc
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨z,mz,by
    rw [Cut.symbolic,left,right];exact ev⟩)

theorem Buried.chords (buried : Buried lo a.pivot hi)
    (lay : HistoricalLayout x root I K u h)
    (model : Forecast x y I J K G b flip a lo hi pkt vs) (ends : ∀ d, Chords x d) :
    ∀ d, Chords y d := by
  intro d c mc
  obtain ⟨z,mz,_,left,right⟩ := model.cuts _ _ mc
  have old := (retained_mem.mp mz).1
  rw [left,right]
  by_cases e : d = b
  · subst d
    obtain ⟨_,_,_,live,_⟩ := lay.physical
    obtain ⟨pre,tail,prior,next⟩ := model.span
    have mp : a.pivot ∈ x.lane b := by simp [prior]
    obtain ⟨τ,pad,cert,_⟩ := lay.logical.geometry.exists
    have tip_live (east : Bool) (mem : (tip east z).point ∈ (x.lane b).map Loc.point) :
        (tip east z).point ∈ (y.lane b).map Loc.point := by
      obtain ⟨v,mv,eq⟩ := List.mem_map.mp mem
      have ne : v ≠ a.pivot := by
        intro same
        subst v
        apply buried.marked
        rw [←linked_addr live.graph (inAll mp),
          tip_unlinked live.graph (cert.directions b) pad.legal (ends b) old east mp eq]
        rfl
      exact List.mem_map.mpr ⟨v,by simp [next,prior] at mv ⊢;tauto,eq⟩
    exact ⟨tip_live true (ends b z old).1,tip_live false (ends b z old).2⟩
  have ne : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
  rw [ne,model.other,←ne]
  exact ends d z old

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
