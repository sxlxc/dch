module

public import DCH.Merger.ExteriorRetention
public import DCH.Merger.VertexCutArray
import Mathlib.Tactic

/-! Exact numerical clipped array and persistent ray records after all
processed real and virtual streaks have been shortened simultaneously. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Exterior
open Overlay
open scoped Classical

theorem initial_clipped_records {A B : List Point} (legal : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point)) (apart : Disjoint A.toFinset B.toFinset) :
    ∃ out : Batch, (buildShortcuts A B).1=some out ∧
      (applyVertexCuts out.cuts B).1=UpperChain (discretize B.toFinset out.cuts.toFinset) ∧
      (buildShortcuts A B).2+(applyVertexCuts out.cuts B).2 ≤ 68*(A.length+B.length)+55 ∧
      (∃ Q : List (PointCertificate A.toFinset B.toFinset out.cuts.toFinset),
        PointCertificate.Maximal Q.toFinset ∧ Q.Pairwise (fun a b => a.origin.1<b.origin.1) ∧
          Q.map Selected.ofCertificate=out.selections) ∧
      (∀ k ∈ out.cuts, k.effective B.toFinset ∧ k.Local (upperClosure A.toFinset) (upperClosure B.toFinset)) ∧
      (out.cuts.toFinset : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure B.toFinset)) ∧
      ∀ p ∈ collection A B, Spaced B.toFinset out.cuts.toFinset p.1.1 p.2.1 (Marks A.toFinset B.toFinset out.selections) := by
  let S := A.toFinset
  let T := B.toFinset
  have ha : A=UpperChain S := legal.1
  have hb : B=UpperChain T := legal.2
  obtain ⟨out,done,cost,_,_,local_,dis,space⟩ := initialize_correct legal gp apart
  obtain ⟨Q,max,sel,_,sort,_⟩ := initializeSelected_full legal
  let F := (collection A B).map Span.cols
  let V := Q.map Selected.ofCertificate
  have data : out=⟨F,V,(sweepShortcuts F V B).1⟩ := by simpa only [buildShortcuts,sel,Option.some.injEq] using done.symm
  have keep := collection_retained gp apart Q max sort
  dsimp only at keep
  rw [←ha,←hb] at keep
  have run : out.cuts=(MarkerGap.scan (selectBands F V).1 B).1 := data ▸ rfl
  have sorted : B.Pairwise (fun a b => a.1<b.1) := hb ▸ upperChain_increasing _
  obtain ⟨ends,ord⟩ := scan_cut_endpoints (selectBands F V).1 B sorted
  rw [←run] at ends ord
  have pts (k : Shortcut) (hk : k ∈ out.cuts) : k.left ∈ upperVertices T ∧ k.right ∈ upperVertices T :=
    ⟨mem_upperChain.mp (by rw [←hb]; exact (ends k hk).1),mem_upperChain.mp (by rw [←hb]; exact (ends k hk).2)⟩
  have array := applyVertexCuts_chain out.cuts ord pts dis
  rw [←hb] at array
  have cap : out.cuts.length ≤ B.length := by
    have un : (out.cuts.map Shortcut.left).Nodup := List.pairwise_map.mpr (ord.imp (fun {a b} lt same =>
      a.ordered.not_ge (lt.le.trans_eq (congrArg Prod.fst same.symm))))
    have all_ : (out.cuts.map Shortcut.left).toFinset ⊆ B.toFinset := by
      intro p hp
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact List.mem_toFinset.mpr (ends k hk).1
    have card := (Finset.card_le_card all_).trans (List.toFinset_card_le B)
    simpa only [List.toFinset_card_of_nodup un,List.length_map] using card
  have w := applyVertexCuts_cost out.cuts B
  refine ⟨out,done,array,by omega,?_,local_,dis,space⟩
  rw [data]
  exact keep

end DCH.Merger.Exterior
