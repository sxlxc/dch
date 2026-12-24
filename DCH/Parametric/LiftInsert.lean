module

public import DCH.Parametric.LiftFrame
import Mathlib.Tactic

/-! Simulate a public addition through both complete rank carries. All
occupied and free slot identities, newly issued chunks, retired chunks,
and both resulting catalogs are recovered from their physical calls. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Lifted
open Kinetic Tournament ChainTree IntervalTree
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ→Merger.Inputs→Merger.LocatorTable→Prop}
  {φ : σ→ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D} {j : ℕ}

structure AddRep {dep} (f : Point→Point) (a b : Added rep dep) : Prop where
  born : b.singleton.born=a.singleton.born.map (piece f)
  joins : List.Forall₂ (PromotionRep f) a.joins b.joins

theorem Frames.add {f : Point≃Point} {a b : Frame hs A j} (rel : Frames f a b)
    (S : Finset Point) (coh : Coherent f S) (scope_ : a.epoch.lines⊆S) (p : Point) (mem : p∈S)
    (big : 256≤j) (room : a.epoch.count+1≤2^(j+1)) (fresh : p∉a.epoch.lines)
    (room' : b.epoch.count+1≤2^(j+1)) (fresh' : f p∉b.epoch.lines) :
    let left := a.add p big room fresh
    let right := b.add (f p) big room' fresh'
    Frames f left.after right.after ∧ AddRep f left.data right.data := by
  let g := degree j
  let h := rankBudget j
  let P := BlockState.primary hs
  let L := a.add p big room fresh
  let R := b.add (f p) big room' fresh'
  let x := (P.singleton p).ret
  let y := (P.singleton (f p)).ret
  let A := a.epoch.head
  let B := b.epoch.head
  let bs := A.ranks
  have ranks : B.ranks=bs := rel.ranks
  have free : B.free=A.free := rel.free
  have sz : b.fresh=a.fresh := rel.fresh
  have seed : y.lines=x.lines.image f := by
    change P.lines (P.singleton (f p)).ret=(P.lines (P.singleton p).ret).image f
    rw [P.leaf_set,P.leaf_set,Finset.image_singleton]
  have ⟨lf,lh,lo,lj,ln⟩ := add_origin hs a.store g h p L.data L.returned
  have ⟨rf,rh,ro,rj,rn⟩ := add_origin hs b.store g h (f p) R.data R.returned
  have lhead : L.data.primary.head=L.after.epoch.head := lh.trans (congrArg Store.head L.updated)
  have rhead : R.data.primary.head=R.after.epoch.head := rh.trans (congrArg Store.head R.updated)
  obtain ⟨u,avail,selected,lrank,lfree,lb,lset⟩ := insertion_shape A g p L.data.primary lf
  obtain ⟨u',avail',selected',rrank,rfree,rb,rset⟩ := insertion_shape B g (f p) R.data.primary rf
  rw [ranks,free] at selected'
  obtain ⟨rfl,rfl⟩ := List.cons.inj (selected.symm.trans selected')
  rw [ranks] at rrank rb rset
  have separate_ := add_apart b (f p) fresh'
  change Apart P (y::(rankData B.blocks.get B.ranks).flatten) at separate_
  rw [ranks] at separate_
  have ⟨final,births⟩ := journal_map hs f S coh A.blocks.get B.blocks.get g 0 x y bs rel.sets
    (fun i => (slot_subset a i).trans scope_) seed (by change P.lines (P.singleton p).ret⊆S;rw [P.leaf_set];exact Finset.singleton_subset_iff.mpr mem)
    (add_apart a p fresh) separate_
  let one := (build a.fresh h [p]).ret
  let other := (build b.fresh h [f p]).ret
  have b0 := build_map f a.fresh h [p]
  have mapped : Trees f one.tree other.tree ∧ other.born=one.born.map (piece f) ∧ other.next=one.next := by
    dsimp only [other];rw [sz];exact b0
  let z := publish h a.chunks one.next one.tree bs L.data.primary.births
  let z' := publish h b.chunks other.next other.tree bs R.data.primary.births
  have related : List.Forall₂ (BirthRep f) L.data.primary.births R.data.primary.births := by rw [lb,rb];exact births
  have pubs : Trees f z.tree z'.tree ∧ z'.next=z.next ∧ List.Forall₂ (PromotionRep f) z.changes z'.changes := by
    dsimp only [z,z'];rw [mapped.2.2];exact publish_map f h a.chunks b.chunks one.next one.tree other.tree bs _ _ rel.trees mapped.1 related
  change L.data.joins=z.changes at lj
  change R.data.joins=(publish h b.chunks other.next other.tree B.ranks R.data.primary.births).changes at rj
  change L.data.store.fresh=z.next at ln
  change R.data.store.fresh=(publish h b.chunks other.next other.tree B.ranks R.data.primary.births).next at rn
  rw [ranks] at rj rn
  have oldSlots := catalogue_shape a.store g h p L.data L.returned u avail selected
  have pick' : (plan g B.ranks).retired++B.free=u::avail := by rw [ranks,free];exact selected
  have newSlots := catalogue_shape b.store g h (f p) R.data R.returned u avail pick'
  refine ⟨⟨R.count.trans ((congrArg (·+1) rel.count).trans L.count.symm),?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [R.geometry,L.geometry,rel.lines,Finset.image_insert]
  · rw [←lhead,←rhead,rrank,lrank]
  · rw [←lhead,←rhead,rfree,lfree]
  · intro i;rw [←lhead,←rhead,lset i,rset i]
    dsimp only [bs]
    by_cases hit : i=u
    · simp only [hit,ite_true];exact final
    · by_cases old : i∈(plan g A.ranks).retired
      · simp only [hit,ite_false,old,ite_true];change P.lines P.empty=(P.lines P.empty).image f;rw [P.empty_set,Finset.image_empty]
      · simp only [hit,ite_false,old];exact rel.sets i
  · intro i
    have l := oldSlots i
    have r := newSlots i
    change L.data.store.chunks.get i=(if i=u then z.tree else if i∈(plan g bs).retired then none else a.chunks.get i) at l
    change R.data.store.chunks.get i=(if i=u then (publish h b.chunks other.next other.tree B.ranks R.data.primary.births).tree else
      if i∈(plan g B.ranks).retired then none else b.chunks.get i) at r
    rw [ranks] at r
    rw [L.updated] at l
    rw [R.updated] at r
    change Trees f (L.after.store.chunks.get i) (R.after.store.chunks.get i);rw [l,r]
    by_cases hit : i=u
    · simp only [hit,ite_true];exact pubs.1
    · by_cases old : i∈(plan g bs).retired
      · simp only [hit,ite_false,old,ite_true];rfl
      · simp only [hit,ite_false,old];exact rel.trees i
  · change R.after.store.fresh=L.after.store.fresh
    rw [←L.updated,←R.updated,ln,rn];exact pubs.2.1
  · rw [lo,ro];exact mapped.2.1
  · rw [lj,rj];exact pubs.2.2

end DCH.Parametric.Outer.Catalog.Lifted
