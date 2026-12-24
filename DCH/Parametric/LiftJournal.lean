module

public import DCH.Parametric.LiftChunks
import Mathlib.Tactic

/-! The merger interface determines every visible output of a rank
carry. Internal locator choices do not enter the lifted comparison. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Lifted
open Kinetic Tournament ChainTree IntervalTree
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ} {rep : σ→Merger.Inputs→Merger.LocatorTable→Prop}
  {φ : σ→ℕ} {C : ℕ} (hs : Merger.Spec ops rep φ C)

structure BirthRep (f : Point→Point) (a b : Birth rep) : Prop where
  rank : b.rank=a.rank
  chain : b.chain=a.chain.map f

theorem union_map {ι : Type} (f : Point→Point) (get get' : ι→Block rep) (rows : List ι)
    (agree : ∀ i, (get' i).lines=(get i).lines.image f) :
    blockUnion (BlockState.primary hs) (rows.map get')=(blockUnion (BlockState.primary hs) (rows.map get)).image f := by
  induction rows with
  | nil => simp [blockUnion]
  | cons k ks ih =>
    simp only [List.map_cons,blockUnion,Finset.image_union,ih]
    exact congrArg (· ∪ _) (agree k)

theorem journal_map {ι : Type} (f : Point≃Point) (S : Finset Point) (coh : Coherent f S)
    (get get' : ι→Block rep) (g rank : ℕ) (x y : Block rep) (bs : Buckets ι)
    (agree : ∀ i,(get' i).lines=(get i).lines.image f) (subset : ∀ i,(get i).lines⊆S)
    (seed : y.lines=x.lines.image f) (small : x.lines⊆S)
    (disj : Apart (BlockState.primary hs) (x::(rankData get bs).flatten))
    (disj' : Apart (BlockState.primary hs) (y::(rankData get' bs).flatten)) :
    let a := journal hs g rank x (rankData get bs)
    let b := journal hs g rank y (rankData get' bs)
    b.final.lines=a.final.lines.image f ∧ List.Forall₂ (BirthRep f) a.steps b.steps := by
  let P := BlockState.primary hs
  induction bs generalizing rank x y with
  | nil => exact ⟨seed,.nil⟩
  | cons q qs ih =>
    by_cases stop : q.length+1<g
    · simp only [rankData,List.map_cons,journal,List.length_map,stop,ite_true]
      exact ⟨seed,.nil⟩
    let src := x::q.map get
    let dst := y::q.map get'
    let a := (group P src).ret
    let b := (group P dst).ret
    have da : Apart P (src++(rankData get qs).flatten) := disj
    have db : Apart P (dst++(rankData get' qs).flatten) := disj'
    have ua : a.lines=blockUnion P src := group_union P src (List.pairwise_append.mp da).1
    have ub : b.lines=blockUnion P dst := group_union P dst (List.pairwise_append.mp db).1
    have members : b.lines=a.lines.image f := by
      rw [ua,ub]
      change y.lines ∪ blockUnion P (q.map get')=(x.lines ∪ blockUnion P (q.map get)).image f
      rw [Finset.image_union,seed,union_map hs f get get' q agree]
    have inS : a.lines⊆S := by
      intro p mp;obtain ⟨k,m,present⟩ := (mem_blockUnion P src _).mp (ua ▸ mp)
      rcases List.mem_cons.mp m with rfl|rest
      · exact small present
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp rest;exact subset i present
    have chain : (envelopeStream b).ret=(envelopeStream a).ret.map f := by
      rw [(envelope_ok b).1,(envelope_ok a).1,members,coh _ inS]
    obtain ⟨final,more⟩ := ih (rank+1) a b members inS (union_separate P src _ da) (union_separate P dst _ db)
    simp only [rankData,List.map_cons,journal,List.length_map,stop,ite_false]
    exact ⟨final,.cons ⟨rfl,chain⟩ more⟩

structure PromotionRep (f : Point→Point) (a b : Promotion) : Prop where
  retired : b.old=a.old.map (List.map (piece f))
  born : b.issued.born=a.issued.born.map (piece f)

theorem publish_map {dep} (f : Point→Point) (h : ℕ) (c d : Cache Catalog.Tree dep) (base : ℕ) (seed seed' : Catalog.Tree)
    (rows : Buckets (Tournament.Route dep)) (as bs : List (Birth rep))
    (trees : ∀ i, Trees f (c.get i) (d.get i)) (s : Trees f seed seed') (births : List.Forall₂ (BirthRep f) as bs) :
    let a := publish h c base seed rows as
    let b := publish h d base seed' rows bs
    Trees f a.tree b.tree ∧ b.next=a.next ∧ List.Forall₂ (PromotionRep f) a.changes b.changes := by
  induction rows generalizing base seed seed' as bs with
  | nil => exact ⟨s,rfl,.nil⟩
  | cons q qs ih =>
    cases births with
    | nil => exact ⟨s,rfl,.nil⟩
    | @cons a b as bs head rest =>
      let made := (build base h a.chain).ret
      let other := (build base h b.chain).ret
      have ⟨built,born,next⟩ := head.chain ▸ build_map f base h a.chain
      change Trees f made.tree other.tree at built
      change other.next=made.next at next
      have tail := ih made.next made.tree other.tree as bs built rest
      let source := seed::q.map c.get
      let source' := seed'::q.map d.get
      have retired : (collect source').ret=(collect source).ret.map (List.map (piece f)) := by
        rw [(collect_ok _).1,(collect_ok _).1]
        simp only [source,source',List.map_cons,List.map_map]
        exact congrArg₂ List.cons s (List.map_congr_left fun i _ => trees i)
      let ta := publish h c made.next made.tree qs as
      let tb := publish h d other.next other.tree qs bs
      have aligned : Trees f ta.tree tb.tree ∧ tb.next=ta.next ∧ List.Forall₂ (PromotionRep f) ta.changes tb.changes := by
        dsimp only [ta,tb];rw [next];exact tail
      exact ⟨aligned.1,aligned.2.1,.cons ⟨retired,born⟩ aligned.2.2⟩

end DCH.Parametric.Outer.Catalog.Lifted
