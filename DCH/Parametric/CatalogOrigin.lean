module

public import DCH.Parametric.IssueCount

/-! Recover the catalog transaction and its original primary call from
the returned record. These equalities connect the publication bounds to
the actual issued chunk identifiers. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree Cslib.Algorithms.Lean
open scoped Classical

theorem add_origin {σ ops rep φ C d} (hs : Merger.Spec (σ := σ) ops rep φ C) (s : Store rep d) (g h : ℕ)
    (p : Point) (v : Added rep d) (done : (s.add hs g h p).ret=some v) :
    let one := (build s.fresh h [p]).ret
    let pub := publish h s.chunks one.next one.tree s.head.ranks v.primary.births
    (s.head.insert hs g p).ret=some v.primary ∧ v.primary.head=v.store.head ∧ v.singleton=one ∧
      v.joins=pub.changes ∧ v.store.fresh=pub.next := by
  cases head : (s.head.insert hs g p).ret with
  | none => simp [Store.add,head] at done
  | some z =>
    cases pool : (plan g s.head.ranks).retired++s.head.free with
    | nil => simp [Store.add,head,pool] at done
    | cons r rest =>
      simp only [Store.add,head,pool,Option.some.injEq] at done
      subst v; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem remove_origin {σ ops rep φ C d} (hs : Merger.Spec (σ := σ) ops rep φ C) (s : Store rep d) (h : ℕ)
    (own : s.head.Owned) (i : Address) (v : Removed rep d) (done : (s.remove hs h own i).ret=some v) :
    let b := v.primary
    let patch := (update (s.chunks.get b.slot) s.fresh h b.point b.exposed).ret
    (s.head.erase hs own i).ret=some b ∧ b.head=v.store.head ∧ v.patch=(if b.hit then some patch else none) ∧
      v.store.fresh=(if b.hit then patch.next else s.fresh) := by
  cases head : (s.head.erase hs own i).ret with
  | none => simp [Store.remove,head] at done
  | some z =>
    cases hit : z.hit <;> simp only [Store.remove,head,hit,Bool.false_eq_true,ite_false,ite_true,Option.some.injEq] at done <;>
      subst v <;> simp [hit]

end DCH.Parametric.Outer.Catalog
