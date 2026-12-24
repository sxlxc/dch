module

public import DCH.JoinDelete.Recreate
import Mathlib.Tactic

/-! Credit for moving a physical record to a shallower leaf. This reserve
is independent of visibility, and hence also covers extraction of marked
records. An internal subtree loses at least two occurrences per moved
point, one at its root and one in the owning child. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

def Node.reserve {σ} : Node σ → ℕ
  | .leaf L => L.toFinset.card
  | .fork a b _ _ => a.reserve + b.reserve + (a.store ∪ b.store).card

/-- The tree can lose additional marked records anywhere on the removal
path. Unvisited subtrees retain their shape and physical contents. -/
inductive Prunes {σ : Type} : Node σ → Node σ → Prop
  | leaf (sub : B.toFinset ⊆ A.toFinset) : Prunes (.leaf A) (.leaf B)
  | fork (left : Prunes a a') (right : Prunes b b') :
      Prunes (.fork a b m loc) (.fork a' b' m' loc')

theorem Prunes.refl {σ} (a : Node σ) : Prunes a a := by
  induction a with
  | leaf _ => exact .leaf Subset.rfl
  | fork _ _ _ _ l r => exact .fork l r

theorem Prunes.trans {σ} {a b c : Node σ} (h : Prunes a b) (i : Prunes b c) : Prunes a c := by
  induction h generalizing c with
  | leaf sub => cases i with | leaf sub' => exact .leaf (sub'.trans sub)
  | fork _ _ l r => cases i with | fork x y => exact .fork (l x) (r y)

theorem Prunes.subset {σ} {a b : Node σ} (h : Prunes a b) : b.store ⊆ a.store := by
  induction h with
  | leaf sub => exact sub
  | fork _ _ l r => exact union_subset_union l r

theorem Prunes.forkAt {σ} {a b : Node σ} (h : Prunes a b) (d : Bool) (r : Node σ) (m loc m' loc') :
    Prunes (forkAt d a r m loc) (forkAt d b r m' loc') := by
  cases d
  · exact .fork h (.refl r)
  · exact .fork (.refl r) h

theorem CleanRun.prunes {σ} {step : PhysicalStep σ} {live s t ps acc out v d g}
    (one : ∀ a p b L, step a p b L → Prunes a.tree b.tree)
    (h : CleanRun step live s ps acc t out v d g) : Prunes s.tree t.tree := by
  induction h with
  | nil => exact .refl _
  | keep _ _ i => exact i
  | drop _ del _ _ i j => exact ((one _ _ _ _ del).trans i).trans j

theorem Visit.prunes {σ ops live step} {s t : TraversalState σ} {p L}
    (one : ∀ a p b L, step a p b L → Prunes a.tree b.tree)
    (h : Visit ops live step s p t L) : Prunes s.tree t.tree := by
  cases h with
  | leaf A B p _ _ => apply Prunes.leaf; intro x; simp; tauto
  | up sub flush _ _ _ loc' => exact ((one _ _ _ _ sub).trans (flush.prunes one)).forkAt ..

theorem physicalRun_prunes {σ ops live} (h : ℕ) {a b : TraversalState σ} {p L}
    (run : physicalRun ops live h a p b L) : Prunes a.tree b.tree := by
  induction h generalizing a b p L with
  | zero => exact run.prunes (by simp)
  | succ h ih => exact run.prunes fun _ _ _ _ sub => ih sub

theorem BatchMove.prunes {σ ops live} {a b : TraversalState σ} {P} (run : BatchMove ops live a P b) :
    Prunes a.tree b.tree := by
  induction run with
  | nil => exact .refl _
  | cons raw flush _ _ more =>
    exact ((physicalRun_prunes _ raw).trans (flush.prunes fun _ _ _ _ h => physicalRun_prunes _ h)).trans more

theorem Prunes.reserve {σ} {a b : Node σ} (run : Prunes a b) :
    b.reserve + a.store.card ≤ a.reserve + b.store.card := by
  induction run with
  | leaf _ => simp [Node.reserve,Node.store,add_comm]
  | fork l r il ir =>
    have hl := card_le_card l.subset
    have hr := card_le_card r.subset
    simp only [Node.reserve,Node.store]
    omega

theorem Prunes.reserve_internal {σ} {a b : Node σ} {m loc t} (rep : σ → Inputs → LocatorTable → Prop)
    (valid : (Node.fork a b m loc).Valid rep) (run : Prunes (.fork a b m loc) t) :
    t.reserve + 2*(Node.fork a b m loc).store.card ≤ (Node.fork a b m loc).reserve + 2*t.store.card := by
  cases run with
  | fork l r =>
    have dl := l.reserve
    have dr := r.reserve
    have dis := valid.2.2.1
    simp only [Node.reserve,Node.store,card_union_of_disjoint dis,
      card_union_of_disjoint (dis.mono l.subset r.subset)]
    omega

/-- In the top extractor node the child is an internal merger. Moving P
one level up saves at least |P| units of the sum of physical path lengths.
Any additional tombstones purged in the same operation only improve this. -/
theorem reserve_move {σ} (rep : σ → Inputs → LocatorTable → Prop) (l r : Node σ) (m loc)
    {t : Node σ} (ok : (Node.fork l r m loc).Valid rep) (change : Prunes (.fork l r m loc) t)
    {P X : Finset Point} (prop : P ⊆ (Node.fork l r m loc).store)
    (oldDis : Disjoint (Node.fork l r m loc).store X) (out : Disjoint t.store P) :
    t.reserve + (X ∪ P).card + (t.store ∪ (X ∪ P)).card + P.card ≤
      (Node.fork l r m loc).reserve + X.card + ((Node.fork l r m loc).store ∪ X).card := by
  let c := Node.fork l r m loc
  have sub := change.subset
  have shrinks : t.store ∪ P ⊆ c.store := union_subset sub prop
  have bound := card_le_card shrinks
  rw [card_union_of_disjoint out] at bound
  have size := change.reserve_internal rep ok
  have dis := oldDis.symm.mono_right prop
  have newDis := Finset.disjoint_union_right.mpr ⟨oldDis.mono_left sub,out⟩
  rw [card_union_of_disjoint newDis,card_union_of_disjoint dis,card_union_of_disjoint oldDis]
  change t.store.card + P.card ≤ (Node.fork l r m loc).store.card at bound
  omega

end DCH.JoinDelete
