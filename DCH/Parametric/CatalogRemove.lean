module

public import DCH.Parametric.CatalogAdd

/-! Physical deletion preserves every unaffected slot and stable chunk
name. The output-sensitive local cost is charged against the number of
hidden lines of the affected block. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog

open Kinetic BlockState Tournament ChainTree JoinDelete Cslib.Algorithms.Lean
open scoped Classical

theorem remove_on {σ ops rep φ C dep} (hs : Merger.Spec (σ := σ) ops rep φ C) (h : ℕ)
    (s : Store rep dep) (own : s.head.Owned) (valid : s.Valid h) (pos : 0<h)
    (i : Address) (del : Deletion rep dep) (run : (s.head.erase hs own i).ret = some del)
    (stored : del.old=s.head.blocks.get del.slot) (member : del.point ∈ del.old.lines)
    (hit : del.hit=true ↔ del.point ∈ UpperChain del.old.lines)
    (reported : del.exposed=newlyVisible del.old.lines (del.old.lines.erase del.point))
    (fields : ∀ r, (del.head.blocks.get r).lines = if r=del.slot then del.old.lines.erase del.point else (s.head.blocks.get r).lines) :
    let z := s.remove hs h own i
    ∃ out, z.ret=some out ∧ out.store.head=del.head ∧ out.primary=del ∧ out.store.Valid h ∧
      (out.patch=none ↔ del.hit=false) ∧
      (∀ v ∈ out.patch, v.tree=out.store.chunks.get del.slot ∧
        ∃ L R : List Piece, sequence (s.chunks.get del.slot) = L++v.retired++R ∧ sequence v.tree=L++v.born++R ∧
          v.left=(L.flatMap Piece.points).getLast? ∧ v.right=(R.flatMap Piece.points).head? ∧
          v.retired.length≤3 ∧ v.born.length*h≤del.exposed.length+7*h) ∧
      z.time+32*hidden (del.old.lines.erase del.point) ≤ (s.head.erase hs own i).time+
        32*hidden del.old.lines+129*del.old.weight.log2+200*h+4*dep+46 := by
  let S := del.old.lines
  let b := s.chunks.get del.slot
  let outer := s.head.erase hs own i
  have old : Represents b S h := by simpa only [b,S,stored] using valid del.slot
  have hiddenPay := hidden_delete member
  have length : (sequence b).length ≤ del.old.weight := catalog_fit old
  have logarithm := log2_mono length
  change (newlyVisible del.old.lines (del.old.lines.erase del.point)).length+_ ≤ _ at hiddenPay
  cases yes : del.hit with
  | false =>
    have invisible : del.point ∉ UpperChain S := fun he => Bool.noConfusion (yes.symm.trans (hit.mpr he))
    have untouched := chain_hidden member invisible
    let out : Removed rep dep := ⟨⟨del.head,s.chunks,s.fresh⟩,del,none⟩
    refine ⟨out,by simp [Store.remove,run,yes,out],rfl,rfl,?_,by simp [out],by simp [out],?_⟩
    · intro r
      rw [fields]; split
      next eq =>
        subst r
        exact ⟨old.1.trans untouched.symm,old.2⟩
      next => exact valid r
    · simp only [Store.remove,run,yes,Bool.false_eq_true,ite_false]
      omega
  | true =>
    let patch := update b s.fresh h del.point del.exposed
    let changed := s.chunks.put del.slot patch.ret.tree
    let out : Removed rep dep := ⟨⟨del.head,changed.ret,patch.ret.next⟩,del,some patch.ret⟩
    obtain ⟨repr,⟨l,r,before,after,left,right⟩,size,_,_,births,cost⟩ :=
      update_ok b S h s.fresh pos old del.point (hit.mp yes) del.exposed reported
    have readSlot (i) : out.store.chunks.get i=if i=del.slot then patch.ret.tree else s.chunks.get i := s.chunks.get_put ..
    refine ⟨out,by simp [Store.remove,run,yes,out,b,patch,changed],rfl,rfl,?_,by simp [out],?_,?_⟩
    · intro j; change Represents (out.store.chunks.get j) (del.head.blocks.get j).lines h
      rw [readSlot,fields]; split
      next => exact repr
      next => exact valid _
    · intro v m; obtain rfl := Option.mem_some_iff.mp m
      exact ⟨by simp [readSlot],l,r,before,after,left,right,size,births⟩
    · simp only [Store.remove,run,yes,ite_true,Cache.put_time]
      change outer.time+patch.time+(3*dep+1)+dep+4+32*hidden (S.erase del.point) ≤ outer.time+32*hidden S+
        129*del.old.weight.log2+200*h+4*dep+46
      change patch.time ≤ 129*(sequence b).length.log2+32*del.exposed.length+200*h+40 at cost
      rw [←reported] at hiddenPay
      change del.exposed.length+hidden (S.erase del.point) ≤ hidden S at hiddenPay
      omega

end DCH.Parametric.Outer.Catalog
