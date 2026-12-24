module

public import DCH.Merger.ReestablishBuffer
public import DCH.Merger.SpliceColumnCore
import Mathlib.Tactic

/-! The reverse search view is represented by the caller packet and
its two retained guards. Absolute indices occur only in the simulation
relation establishing the interpretation of local array reads. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView.Valid
open Set Overlay
open scoped Classical
variable {V T : Finset Point} {v : SpliceView} (edit : v.Valid V T)
include edit

theorem patch_sorted : v.patch.Pairwise (fun a b => a.1<b.1) :=
  (window_canonical edit.new_patch) ▸ upperChain_increasing v.patch.toFinset

def packetColumns := ColumnArray.build v.patch edit.patch_sorted

theorem packet_columns_simulate (back : ColumnArray (UpperChain T)) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) :
    let local_ := edit.packetColumns
    let ghost := edit.packetArray back
    local_.keys.size=v.patch.length ∧ ghost.keys.size=v.patch.length ∧
      (∀ i (a : i<local_.keys.size) (b : i<ghost.keys.size),local_.keys.get ⟨i,a⟩=ghost.keys.get ⟨i,b⟩) ∧
      (∀ x∈Icc l.1 r.1,local_.vertical x=ghost.vertical x) := by
  let D := edit.packetColumns
  let G := edit.packetArray back
  have sd : D.keys.size=v.patch.length := by simp [D,packetColumns,ColumnArray.build,SplitArraySpec.build,SplitArraySpec.size]
  have sg : G.keys.size=v.patch.length := by simp [G,packetArray,ColumnArray.window,SplitArraySpec.size]
  refine ⟨sd,sg,?_,?_⟩
  · intro i a b
    have bound : i<v.patch.length := sd ▸ a
    have localKey : D.keys.get ⟨i,a⟩=v.patch[i].1 := by simp [D,packetColumns,ColumnArray.build,SplitArraySpec.build,SplitArraySpec.get]
    have key {X P M Q : List Point} (arr : ColumnArray X) (split : X=P++M++Q) (inside : i<M.length) :
        arr.keys.data[P.length+i]'(by simp [arr.keys_eq,split];omega)=M[i].1 := by
      rw [arr.key_eq];subst X
      rw [List.getElem_append_left (by simp;omega),List.getElem_append_right (by omega)];simp
    exact localKey.trans (key back edit.new_patch bound).symm
  · intro x h
    have span := anchor_spans (p:=(x,0)) left right h
    have big : Spans (UpperChain T) x := by
      obtain ⟨⟨p,pm,le⟩,q,qm,ge⟩ := span
      rw [edit.new_patch];exact ⟨⟨p,List.mem_append_left _ (List.mem_append_right _ pm),le⟩,q,List.mem_append_left _ (List.mem_append_right _ qm),ge⟩
    have p := (graph_roof edit.patch_sorted _).mp (D.vertical_on edit.patch_sorted (ColumnArray.valid_build _ _) span)
    have q := (graph_roof (upperChain_increasing T) _).mp (G.vertical_on (upperChain_increasing T) (edit.packetArray_valid back left right h) big)
    exact Prod.ext ((D.vertical_x x).trans (G.vertical_x x).symm)
      ((by simpa only [D.vertical_x] using p.2 : (D.vertical x).2=roof v.patch x).trans
        ((window_height edit.new_patch span).trans (by simpa only [G.vertical_x] using q.2.symm)))

end DCH.Merger.SpliceView.Valid
