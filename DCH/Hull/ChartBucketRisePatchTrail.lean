module

public import DCH.Hull.ChartBucketRisePatchResolve
import Mathlib.Tactic

/-! Local ownership for the copied search directions. A turn can change its
own three records. Each later frame and each untouched sibling is read
outside those records. -/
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

variable {root : ℕ} {fs : List (Page.Frame α)}

def touch (A : Finset ℕ) (d x y : ℕ) := Insert.insert d (Insert.insert x (Insert.insert y A))

theorem apart : mask h (touch A d x y)=outside (mask h A) d x y := by
  apply Finmap.ext_lookup
  intro z
  simp only [touch,mask_lookup,outside,Arena.clearedRows_lookup,Finset.mem_insert,List.mem_cons,
    List.not_mem_nil,or_false]
  split_ifs <;> grind

theorem Changed.kept (edit : Changed h k d x y) : Kept (outside h d x y) k := by
  intro z row rd
  rw [outside,Arena.clearedRows_lookup] at rd
  split at rd
  · contradiction
  rename_i fresh
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh
  rw [edit.frame _ fresh.1 fresh.2.1 fresh.2.2];exact rd

theorem Focus.left {lo' p'} (f : Focus h true ptr tail n d x y i j lo hi p q) :
    Focus h true ptr tail n d x y i j lo' hi p' q := by
  obtain ⟨rd,site,u,v,hit,same⟩ := f
  exact ⟨rd,site,u,v,hit,by simpa only [ite_true] using same⟩

theorem Focus.right {hi' q'} (f : Focus h false ptr tail n d x y i j lo hi p q) :
    Focus h false ptr tail n d x y i j lo hi' p q' := by
  obtain ⟨rd,site,u,v,hit,same⟩ := f
  exact ⟨rd,site,u,v,hit,by simpa only [Bool.false_eq_true,ite_false] using same⟩

inductive Trail (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) :
    Rows 4 → ℕ → Word → List (Page.Frame α) → Finset ℕ → ℕ → Prop
  | done {h : _} {n : _} : Trail addr slot fb tag h n .nil [] ∅ n
  | left {h : _} {ptr : _} {tail : _} {n : _} {d : _} {x : _} {y : _} {i : _} {j : _} {lo : _} {hi : _} {p : _} {q : _} {r : _} {fs : _} {A : _} {root : _}
      (focus : Focus (mask h A) true ptr tail n d x y i j lo hi p q)
      (sibling : Ready addr slot fb tag (outside (mask h A) d x y) r j q hi)
      (rest : Trail addr slot fb tag (outside h d x y) n tail fs A root) :
      Trail addr slot fb tag h i ptr (.left r::fs) (touch A d x y) root
  | right {h : _} {ptr : _} {tail : _} {n : _} {d : _} {x : _} {y : _} {i : _} {j : _} {lo : _} {hi : _} {p : _} {q : _} {l : _} {fs : _} {A : _} {root : _}
      (focus : Focus (mask h A) false ptr tail n d x y i j lo hi p q)
      (sibling : Ready addr slot fb tag (outside (mask h A) d x y) l i lo p)
      (rest : Trail addr slot fb tag (outside h d x y) n tail fs A root) :
      Trail addr slot fb tag h j ptr (.right l::fs) (touch A d x y) root

theorem Trail.mono (path : Trail addr slot fb tag h n ptr fs A root) (keep : Kept h k) :
    Trail addr slot fb tag k n ptr fs A root := by
  induction path generalizing k with
  | done => exact .done
  | left focus sib _ ih =>
    exact .left (focus.mono (hide keep _)) (sib.mono (exclude (hide keep _) _ _ _)) (ih (exclude keep _ _ _))
  | right focus sib _ ih =>
    exact .right (focus.mono (hide keep _)) (sib.mono (exclude (hide keep _) _ _ _)) (ih (exclude keep _ _ _))

theorem Trail.nonempty {x₀ : Page.Frame α} (path : Trail addr slot fb tag h n ptr (x₀::fs) A root) : ptr≠.nil := by
  cases path with
  | left focus | right focus =>
    obtain ⟨_,rfl,_⟩ := focus.frame
    simp

structure Effect (h k : Rows 4) (A : Finset ℕ) : Prop where
  shape : k.keys=h.keys
  frame : ∀z,z∉A → k.lookup z=h.lookup z

theorem Effect.join {m : Rows 4} (f : Effect k m A) (e : Changed h k d x y) :
    Effect h m (touch A d x y) := by
  refine ⟨f.shape.trans e.shape,?_⟩
  intro z hz
  simp only [touch,Finset.mem_insert,not_or] at hz
  exact (f.frame _ hz.2.2.2).trans (e.frame _ hz.1 hz.2.1 hz.2.2.1)

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
