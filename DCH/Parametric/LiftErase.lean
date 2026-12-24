module

public import DCH.Parametric.LiftFrame
import Mathlib.Tactic

/-! A live original ticket has a matching live cell in the same lifted
rank slot. Hidden deletions, new envelope vertices, and the local
replacement window agree in both executions. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Lifted
open Kinetic Tournament ChainTree IntervalTree JoinDelete
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ→Merger.Inputs→Merger.LocatorTable→Prop}
  {φ : σ→ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D} {j : ℕ}

theorem exposure_map (f : Point≃Point) (S B : Finset Point) (coh : Coherent f S) (sub : B⊆S) (p : Point) :
    newlyVisible (B.image f) ((B.image f).erase (f p)) = (newlyVisible B (B.erase p)).map f := by
  rw [←erase_image];unfold newlyVisible
  rw [coh _ sub,coh _ ((Finset.erase_subset ..).trans sub),List.filter_map]
  congr 1
  apply List.filter_congr;intro a _
  change decide (f a ∉ (UpperChain B).map f) = decide (a ∉ UpperChain B)
  have iff_ : f a ∈ (UpperChain B).map f ↔ a ∈ UpperChain B := ⟨fun m => by
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp m;exact f.injective eq ▸ hx,List.mem_map_of_mem⟩
  exact decide_eq_decide.mpr iff_.not

structure DelRep {dep} (f : Point→Point) (a b : Removed rep dep) : Prop where
  point : b.primary.point=f a.primary.point
  patch : Option.Rel (PatchRep f) a.patch b.patch

theorem Frames.erase {f : Point≃Point} {a b : Frame hs A j} (rel : Frames f a b)
    (S : Finset Point) (coh : Coherent f S) (scope_ : a.epoch.lines⊆S)
    (i : Address) (c : Cell (epochHeight j)) (loc : a.epoch.head.directory.cells i=some c) (alive : c.live=true)
    (k : Address) (d : Cell (epochHeight j)) (loc' : b.epoch.head.directory.cells k=some d) (alive' : d.live=true)
    (slot : d.slot=c.slot) (pt : d.line=f c.line) (big : 256≤j) (mon : Monotone D) :
    let left := a.erase i c loc alive big mon
    let right := b.erase k d loc' alive' big mon
    Frames f left.after right.after ∧ DelRep f left.data right.data := by
  let L := a.erase i c loc alive big mon
  let R := b.erase k d loc' alive' big mon
  let B := (a.epoch.head.blocks.get c.slot).lines
  let h := rankBudget j
  have sub := (slot_subset a c.slot).trans scope_
  have related : (b.epoch.head.blocks.get d.slot).lines=B.image f := slot ▸ rel.sets _
  obtain ⟨_,_,lp,lf⟩ := remove_origin hs a.store h a.epoch.valid.2.2 i L.data L.returned
  obtain ⟨_,_,rp,rf⟩ := remove_origin hs b.store h b.epoch.valid.2.2 k R.data R.returned
  have line : R.data.primary.point=f L.data.primary.point := R.line.trans (pt.trans (congrArg f L.line.symm))
  have seen : R.data.primary.hit=true ↔ L.data.primary.hit=true := by
    rw [R.hit,L.hit,related,pt,coh _ sub];simp
  have hidden : R.data.primary.hit=L.data.primary.hit := Bool.eq_iff_iff.mpr seen
  have exp : R.data.primary.exposed=L.data.primary.exposed.map f := by
    rw [R.exposed,L.exposed,related,pt];exact exposure_map f S B coh sub c.line
  have changes : Option.Rel (PatchRep f) L.data.patch R.data.patch ∧ R.data.store.fresh=L.data.store.fresh := by
    rw [lp,rp,lf,rf,hidden]
    cases flag : L.data.primary.hit with
    | false => exact ⟨.none,rel.fresh⟩
    | true =>
      have source : c.line∈UpperChain B := L.hit.mp flag
      have raw := update_map f (lhs:=a.valid c.slot) (rhs:=related ▸ b.valid d.slot)
        (s:=a.chunks.get c.slot) (t:=b.chunks.get d.slot)
        (slot ▸ rel.trees c.slot) c.line source L.data.primary.exposed (base:=a.fresh)
      simp only [L.slot,R.slot,L.line,R.line,pt,exp,show b.store.fresh=a.fresh from rel.fresh,ite_true]
      exact ⟨.some raw,raw.next⟩
  have afterTrees (u) : Trees f ((L.data.patch.map Patch.tree).getD (a.chunks.get u))
      ((R.data.patch.map Patch.tree).getD (b.chunks.get u)) := by
    obtain hrel := changes.1
    generalize L.data.patch=x at hrel ⊢;generalize R.data.patch=y at hrel ⊢
    cases hrel with | none => exact rel.trees _ | some pair => exact pair.tree
  have lslots := erase_layout hs a.store h a.epoch.valid.2.2 i L.data L.returned
  have rslots := erase_layout hs b.store h b.epoch.valid.2.2 k R.data R.returned
  refine ⟨⟨R.count.trans (rel.count.trans L.count.symm),?_,R.ranks.trans (rel.ranks.trans L.ranks.symm),
    (erase_free ..).trans (rel.free.trans (erase_free ..).symm),?_,?_,?_⟩,line,changes.1⟩
  · rw [R.geometry,L.geometry,pt,rel.lines,erase_image]
  · intro u;rw [R.blocks,L.blocks,slot,pt,rel.sets]
    by_cases at_ : u=c.slot <;> simp [at_,erase_image,rel.sets]
  · intro u;have aSlot := lslots u;have bSlot := rslots u
    rw [L.updated,L.slot] at aSlot;rw [R.updated,R.slot,slot] at bSlot
    change Trees f (L.after.store.chunks.get u) (R.after.store.chunks.get u)
    rw [aSlot,bSlot];by_cases at_ : u=c.slot
    · simp only [at_,ite_true];exact afterTrees c.slot
    · simp only [at_,ite_false];exact rel.trees u
  · exact (congrArg Store.fresh R.updated).symm.trans (changes.2.trans (congrArg Store.fresh L.updated))

end DCH.Parametric.Outer.Catalog.Lifted
