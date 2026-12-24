module

public import DCH.Hull.ChartBucketRisePatchPlan
import Mathlib.Tactic

/-! Combining the original read-only page structure with the recorded
addresses gives the loop invariant for closing precisely the reversed
path. The masks in the proof account for every overwritten ancestor. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


variable {p q lo hi lv rv : ℕ} {s t : Mem}
variable {A B : Finset ℕ} {left_ : Bool} {ptr tail : Word}
open PairPage (mask mask_keep mask_lookup mask_keys)

variable {root : ℕ} {fs : List (Page.Frame α)} {f : Page.Frame α}
open HierarchySeekMachine (flagWord)
open Merger.Physical.BridgeCode (set)

variable {marks : List Mark} {leaf : ℕ} {R : Finset ℕ}

theorem loosen (h : Rows 4) (le : A⊆B) : Kept (mask h B) (mask h A) := by
  intro j row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i off
  rw [mask_lookup,ite_eq_right (fun hi => off (le hi))];exact rd

theorem merge (h : Rows 4) (A B : Finset ℕ) : mask (mask h A) B=mask h (A∪B) := by
  apply Finmap.ext_lookup
  intro j
  simp only [mask_lookup,Finset.mem_union]
  split_ifs <;> grind

theorem zero (h : Rows 4) : mask h ∅=h := by
  apply Finmap.ext_lookup
  simp [mask_lookup]

theorem corridor {v : ℕ} :
    Kept (mask (mask h (A∪Insert.insert v R)) B) (mask (mask h (R∪B)) A) ∧
    Kept (mask h (Insert.insert v R∪touch B d x y)) (outside (mask h (R∪B)) d x y) ∧
    Kept (outside (mask h (A∪Insert.insert v R)) d x y) (mask h (touch A d x y∪R)) := by
  rw [merge,merge,←apart,←apart]
  refine ⟨loosen _ ?_,loosen _ ?_,loosen _ ?_⟩
  all_goals
    intro j hit
    simp only [touch,Finset.mem_insert,Finset.mem_union] at hit ⊢
    tauto

theorem emerge {acc : Word} {gs : List (Page.Frame α)}
    (current : Plan addr slot fb tag (mask h (A∪R)) n lo hi fs marks leaf B)
    (back : Back h acc marks ptr R)
    (above : Trail addr slot fb tag (mask h (R∪B)) n acc gs A root)
    (old : Disjoint R A) :
    Trail addr slot fb tag h leaf ptr (fs.reverse++gs) (A∪B) root := by
  induction fs generalizing R A B n lo hi marks acc gs with
  | nil =>
    cases current
    cases back
    simpa [zero] using above
  | cons f fs ih =>
    have off : Disjoint R B := by
      apply Finset.disjoint_left.mpr
      intro j hj mem
      have inside := current.live mem
      rw [mask_keys] at inside
      exact (Finset.mem_sdiff.mp inside).2 (Finset.mem_union_right _ hj)
    cases current with
    | @left _ n d x y i j lo hi p q r _ marks leaf B site cut sibling down =>
      cases back with
      | @cons _ _ _ _ v R rd fresh rest =>
        have avoid := Finset.disjoint_insert_left.mp old
        have away := Finset.disjoint_insert_left.mp off
        obtain ⟨sites,previous,next⟩ := corridor (h:=h) (A:=A) (B:=B) (R:=R)
          (v:=v) (d:=d) (x:=x) (y:=y)
        have frame : (mask (mask h (R∪B)) A).lookup v=some (cell true n hi acc) := by
          have ne : v∉B := fun bad => away.1 (by simp [touch,bad])
          rw [mask_lookup,ite_eq_right avoid.1,mask_lookup,ite_eq_right (by simp [fresh,ne])]
          exact rd
        have trail := Trail.left (lo:=lo)
          (show Focus (mask (mask h (R∪B)) A) true (.ptr v) acc n d x y i j lo hi p q from
            ⟨⟨v,rfl,frame⟩,site.mono sites,p,q,sites _ _ cut,rfl⟩)
          (sibling.mono (exclude sites _ _ _)) (above.mono previous)
        have dis : Disjoint R (touch A d x y) := by
          simp only [touch,Finset.disjoint_insert_right] at away ⊢
          exact ⟨away.2.1,away.2.2.1,away.2.2.2.1,avoid.2⟩
        have out := ih (down.mono next) rest trail dis
        simpa [List.reverse_cons,touch,Finset.insert_union,Finset.union_insert] using out
    | @right _ n d x y i j lo hi p q l _ marks leaf B site cut sibling down =>
      cases back with
      | @cons _ _ _ _ v R rd fresh rest =>
        have avoid := Finset.disjoint_insert_left.mp old
        have away := Finset.disjoint_insert_left.mp off
        obtain ⟨sites,previous,next⟩ := corridor (h:=h) (A:=A) (B:=B) (R:=R)
          (v:=v) (d:=d) (x:=x) (y:=y)
        have frame : (mask (mask h (R∪B)) A).lookup v=some (cell false n lo acc) := by
          have ne : v∉B := fun bad => away.1 (by simp [touch,bad])
          rw [mask_lookup,ite_eq_right avoid.1,mask_lookup,ite_eq_right (by simp [fresh,ne])]
          exact rd
        have trail := Trail.right (hi:=hi)
          (show Focus (mask (mask h (R∪B)) A) false (.ptr v) acc n d x y i j lo hi p q from
            ⟨⟨v,rfl,frame⟩,site.mono sites,p,q,sites _ _ cut,rfl⟩)
          (sibling.mono (exclude sites _ _ _)) (above.mono previous)
        have dis : Disjoint R (touch A d x y) := by
          simp only [touch,Finset.disjoint_insert_right] at away ⊢
          exact ⟨away.2.1,away.2.2.1,away.2.2.2.1,avoid.2⟩
        have out := ih (down.mono next) rest trail dis
        simpa [List.reverse_cons,touch,Finset.insert_union,Finset.union_insert] using out

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
