module

public import DCH.Merger.Machine.SoloRepresentation
import Mathlib.Tactic

/-! Exact public geometry and space accounting for the two physical
replacement branches, including an identical fresh caller coordinate. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SoloMachine
open PointerMachine FingerTree.Code SourceSplice

theorem edit_effect {I : Inputs} {d : Bool} {q : Cell} {pre xs post : List Cell} (legal : I.Legal)
    (empty : I.side (!d)=[]) (edit : LegalReplace I d q.point (xs.map Cell.point)) (old : I.side d=(pre++q::post).map Cell.point) :
    let new_ := I.replace d q.point (xs.map Cell.point)
    (pre++SoloReplace.install q xs++post).map Cell.point=new_.side d ∧
      (SoloReplace.report q xs).map Cell.point=I.report new_ ∧
      SoloReplace.report q xs ⊆ pre++SoloReplace.install q xs++post ∧
      ∀ z∈pre++q::post, z.point∈new_.visible →
        ∃ u∈pre++SoloReplace.install q xs++post, u.point=z.point ∧ u.addr=z.addr := by
  dsimp only
  have ord := (BaseChain.of_canonical (legal.side_canonical d)).increasing
  have eq : I.side d=pre.map Cell.point++q.point::post.map Cell.point := by simpa using old
  rw [eq] at ord
  have absent : q.point∉pre.map Cell.point := fun h => ((List.pairwise_append.mp ord).2.2 _ h _ List.mem_cons_self).false
  have tail : q.point∉post.map Cell.point := fun h => ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ h).false
  have after_ := (Solo.side_after I d q.point (xs.map Cell.point)).trans
    ((congrArg (splice q.point (xs.map Cell.point)) eq).trans (splice_at _ _ _ _ absent))
  have vis := Solo.visible d edit.result ((Solo.other_after I d q.point (xs.map Cell.point)).trans empty)
  refine ⟨by simp [after_,install_points],?_⟩
  by_cases keep : q.point∈xs.map Cell.point
  · have one := Solo.retain_one legal edit keep
    cases xs with
    | nil => simp at keep
    | cons x xs =>
      obtain ⟨coord,et⟩ := List.cons.inj one
      obtain rfl : xs=[] := List.map_eq_nil_iff.mp et
      have seq : (I.replace d q.point ([x].map Cell.point)).visible=I.visible := by
        rw [vis,after_,Solo.visible d legal empty,eq]; simp [coord]
      refine ⟨by unfold Inputs.report; rw [seq]; simp [SoloReplace.report,coord],by simp [SoloReplace.report,coord],?_⟩
      intro z hz _
      simp only [SoloReplace.install,coord,ite_true,List.singleton_append,List.append_assoc]
      rcases List.mem_append.mp hz with a|a
      · exact ⟨z,List.mem_append_left _ a,rfl,rfl⟩
      · rcases List.mem_cons.mp a with eq|b
        · exact ⟨Rebase.withBase q x,List.mem_append_right _ List.mem_cons_self,eq ▸ rfl,eq ▸ rfl⟩
        · exact ⟨z,List.mem_append_right _ (.tail _ b),rfl,rfl⟩
  · have asxs : SoloReplace.install q xs=xs := by
      cases xs with
      | nil => rfl
      | cons x xs =>
        have ne : x.point≠q.point := fun e => keep (e ▸ List.mem_cons_self)
        simp [SoloReplace.install,ne]
    have actual := (Solo.edit_geometry legal edit empty eq keep).2.1
    rw [asxs]
    refine ⟨by simp [SoloReplace.report,keep,actual],by simp only [SoloReplace.report,keep,ite_false]; exact fun x h => List.mem_append_left _ (List.mem_append_right _ h),?_⟩
    intro z hz visible
    rcases List.mem_append.mp hz with a|a
    · exact ⟨z,List.mem_append_left _ (List.mem_append_left _ a),rfl,rfl⟩
    · rcases List.mem_cons.mp a with zz|b
      · rw [zz,vis,after_] at visible
        simp [absent,tail,keep] at visible
      · exact ⟨z,List.mem_append_right _ b,rfl,rfl⟩

set_option maxHeartbeats 4000000 in
theorem capacity (s : program.machine.State) (root : ℕ) (pre post xs : List Cell) (q : Cell)
    (source : Thread s.heap root (pre++q::post)) (oldBound : s.heap.keys.card≤2*(pre++q::post).length+1)
    (L : List Point) (reuse : Point → Option ℕ) (data : Decoded s (program.marshalUsing s reuse L) L xs)
    (single : q.point∈L → L=[q.point]) {total : ℕ}
    (released : total+SoloReplace.released q xs=(program.marshalUsing s reuse L).state.heap.keys.card) :
    total≤2*(pre++SoloReplace.install q xs++post).length+1 := by
  have instLen : (SoloReplace.install q xs).length=xs.length := by simpa using congrArg List.length (install_points q xs)
  have len : xs.length=L.length := by simpa using congrArg List.length data.values
  simp only [List.length_append,List.length_cons] at oldBound ⊢
  rw [instLen]
  by_cases exceptional : q.point∈xs.map Cell.point ∧ xs.head?.map Cell.base=some q.base
  · have singleton := single (data.values ▸ exceptional.1)
    subst L
    cases xs with
    | nil => simp at exceptional
    | cons x xs =>
      obtain ⟨xq,rest⟩ := List.cons.inj data.values
      obtain rfl : xs=[] := List.map_eq_nil_iff.mp rest
      have xb : x.base=q.base := Option.some.inj exceptional.2
      have own := Chain.hasPayload source.cells (List.mem_append_right _ (List.mem_cons_self (a:=q) (l:=post)))
      obtain ⟨row,lookup,_,_⟩ := own.2
      have live : q.base∈s.heap.keys := Finmap.mem_of_lookup_eq_some lookup
      have bases := data.bases
      cases available : reuse q.point with
      | none =>
        have eb : x.base=s.fresh := by simpa [Program.marshalUsing,available,xq] using bases
        exact False.elim (PointerMachine.fresh_not_mem s ((xb.symm.trans eb) ▸ live))
      | some a =>
        simp [SoloReplace.released,Program.marshalUsing,available,Program.allocPair,insertKeys,
          Finset.card_insert_of_notMem (PointerMachine.fresh_not_mem s),xb,xq] at released
        simp; omega
  · have pack := data.size
    simp only [SoloReplace.released,exceptional,ite_false] at released
    omega

end DCH.Merger.Physical.SoloMachine
