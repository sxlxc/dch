module

public import DCH.Kinetic.ChainSplice

/-! The searchable index performs exactly the ordered replacement reported
by Join--Delete. Two neighboring records receive their new links. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.ChainTree

open Merger Cslib.Algorithms.Lean

theorem replaceVisible_ok {s : Index} (b : Border) (p : Point) (new : List Point)
    (src : sequence s = (links none (b.whole [p]) none).reverse) (sort : Descending (sequence s)) :
    sequence (replaceVisible s p new).ret = (links none (b.whole new) none).reverse ∧
    (replaceVisible s p new).time ≤ 114*(sequence s).length.log2+13*new.length+50 := by
  let H := b.upperPart.reverse
  let L := b.lowerPart.reverse
  let hi := b.hi p
  let lo := b.lo p
  let q := b.pivot p
  have shape : sequence s = H++hi.toList++[q]++lo.toList++L := src.trans (b.source p)
  have old : (atPoint s p).ret = some q := atPoint_ok
    (l := H++hi.toList) (r := lo.toList++L) (v := q) (by simpa [List.append_assoc] using shape) sort
  have hm : hi.map Neighbors.point = b.upper := by
    cases e : b.upper <;> simp [hi,Border.hi,e]
  have lm : lo.map Neighbors.point = b.lower := by
    cases e : b.lower <;> simp [lo,Border.lo,e]
  have hv := atOptional_ok H (q::(lo.toList++L)) hi (by simpa [List.append_assoc] using shape) sort
  have lv := atOptional_ok (H++hi.toList++[q]) L lo shape sort
  rw [hm] at hv
  rw [lm] at lv
  have hp : hi.bind Neighbors.next = b.after_.head? := by
    cases e : b.upper with
    | none => simp [hi,Border.hi,e,b.rightEnd e]
    | some a => simp [hi,Border.hi,e]
  have lp : lo.bind Neighbors.prev = b.before.getLast? := by
    cases e : b.lower with
    | none => simp [lo,Border.lo,e,b.leftEnd e]
    | some a => simp [lo,Border.lo,e]
  let updates := (b.middle new).reverse
  obtain ⟨written,cost⟩ := writeWindow_spec H L hi lo q shape sort updates
  rw [hm,lm] at written cost
  change sequence (writeWindow s p b.upper b.lower updates).ret = _ at written
  change (writeWindow s p b.upper b.lower updates).time ≤ _ at cost
  have hcount : updates.length ≤ new.length+2 := by
    have length := congrArg List.length (links_points b.before.getLast? (b.lower.toList++new++b.upper.toList) b.after_.head?)
    simp only [List.length_map,List.length_append] at length
    change (b.middle new).reverse.length ≤ _
    rw [List.length_reverse]
    change (links _ _ _).length ≤ _
    rw [length]
    cases b.lower <;> cases b.upper <;> simp <;> omega
  have ht := height_le s
  have cl := atOptional_cost s b.lower
  have ch := atOptional_cost s b.upper
  change _ ≤ _ + _ at cost
  simp only [replaceVisible,TimeM.ret_bind,TimeM.time_bind,old]
  change _ ∧ (atPoint s p).time + ((atOptional s b.lower).time + ((atOptional s b.upper).time +
    ((writeWindow s p b.upper b.lower _).time+(5*new.length+15)))) ≤ _
  change _ = _ at lv hv
  simp only [show q.prev = b.lower by rfl,show q.next = b.upper by rfl,lv,hv,lp,hp]
  refine ⟨?_,?_⟩
  · rw [b.parts]
    simpa [H,L,updates,Border.middle,List.reverse_append,List.append_assoc] using written
  · change 3*height s+1+((atOptional s b.lower).time+((atOptional s b.upper).time+
      ((writeWindow s p b.upper b.lower updates).time+(5*new.length+15)))) ≤ _
    omega

theorem delete_index {s : Index} {S : Finset Point} (rep : TreeRep s S) {p : Point}
    (exposed : p ∈ UpperChain S) :
    let fresh := JoinDelete.newlyVisible S (S.erase p)
    TreeRep (replaceVisible s p fresh).ret (S.erase p) ∧
      (replaceVisible s p fresh).time ≤ 114*(UpperChain S).length.log2 + 13*fresh.length+50 := by
  let fresh := JoinDelete.newlyVisible S (S.erase p)
  obtain ⟨l,r,old⟩ := List.append_of_mem exposed
  obtain ⟨b,shape⟩ := Border.of_split l r
  have before : UpperChain S = b.whole [p] := by simpa [shape] using old
  have after' : UpperChain (S.erase p) = b.whole fresh := by
    rw [shape]
    exact JoinDelete.chain_splice (Finset.notMem_erase p S) (upperClosure_mono (Finset.erase_subset ..))
      (fun a ha ne => Finset.mem_erase.mpr ⟨ne,upperVertices_subset _ (mem_vertexFinset.mp ha)⟩) old
  have ordered : Descending (sequence s) := rep ▸ record_order S
  have src : sequence s = (links none (b.whole [p]) none).reverse := by
    change sequence s = chainRecords S at rep
    simpa [chainRecords,before] using rep
  obtain ⟨correct,cost⟩ := replaceVisible_ok b p fresh src ordered
  have len := congrArg List.length (record_points S)
  simp only [List.length_map,List.length_reverse] at len
  exact ⟨by simpa [TreeRep,chainRecords,after'] using correct,by rwa [rep,len] at cost⟩

end DCH.Kinetic.ChainTree
