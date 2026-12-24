module

public import DCH.Hull.ChartBucketRisePatchStack
import Mathlib.Tactic

/-! One complete turn of the ancestor loop, retaining the saved control
stack and protecting the remaining writable ancestors. The two children
are supplied only by their physical search views. -/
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
    {l r : Page α} {h k : Rows 4} {i j d n hd left right a b x y z u v w : ℕ}


variable {p q lo hi lv rv : ℕ} {s t : Mem}
variable {A B : Finset ℕ} {left_ : Bool} {ptr tail : Word}
open PairPage (mask mask_keep mask_lookup mask_keys)


def resolve : Routine 32 4 := .seq 0 (pull.code 0) refresh

theorem resolve_stable : RecordFields.Stable resolve :=
  (RecordFields.script_stable _ _).seq refresh_stable _

theorem Focus.mono (f : Focus h left_ ptr tail n d x y i j lo hi p q)
    (keep : Kept h k) : Focus k left_ ptr tail n d x y i j lo hi p q := by
  obtain ⟨⟨u,ptr_,rd⟩,old,v,w,sep,pair⟩ := f
  exact ⟨⟨u,ptr_,keep _ _ rd⟩,old.mono keep,v,w,keep _ _ sep,pair⟩

theorem restrict (keep : Kept k h) (off : Disjoint k.keys A) : Kept k (mask h A) := by
  intro j row rd
  have clear := Finset.disjoint_left.mp off (Finmap.mem_of_lookup_eq_some rd)
  rw [mask_lookup,ite_eq_right clear];exact keep _ _ rd

theorem trim : Kept (mask h A) h := by
  intro j row rd
  rw [mask_lookup] at rd
  split at rd <;> first | contradiction | exact rd

theorem hide (keep : Kept h k) (A : Finset ℕ) : Kept (mask h A) (mask k A) :=
  restrict (fun _ _ rd => keep _ _ (trim _ _ rd)) (by rw [mask_keys];exact Finset.sdiff_disjoint)

theorem exclude (keep : Kept h k) (d x y : ℕ) : Kept (outside h d x y) (outside k d x y) := by
  intro j row rd
  rw [outside,Arena.clearedRows_lookup] at rd ⊢
  split at rd
  · contradiction
  rename_i free
  rw [ite_eq_right free];exact keep _ _ rd

theorem resolve_runs (s : Mem)
    (f : Focus (mask s.heap A) left_ ptr tail n d x y i j lo hi p q)
    (lhs : Ready addr slot fb tag (outside (mask s.heap A) d x y) l i lo p)
    (rhs : Ready addr slot fb tag (outside (mask s.heap A) d x y) r j q hi)
    (input : Input s (child left_ lo q) (child left_ p hi) ptr) :
    ∃t,resolve.Runs s t 132 s.size ∧ Changed s.heap t.heap d x y ∧ Input t lo hi tail ∧
      Ready addr slot fb tag (mask t.heap A) (Page.link l r) n lo hi ∧
      ∀m : Fin 32,27 ≤ m.val → t.reg m=s.reg m := by
  have held : Kept (mask s.heap A) s.heap := trim
  obtain ⟨a,uk,u⟩ := lhs.stored
  obtain ⟨b,vk,v⟩ := rhs.stored
  have low : Kept (outside (mask s.heap A) d x y) s.heap := fun _ _ rd => held _ _ (prior _ _ rd)
  obtain ⟨_,lh,_,ld⟩ := (u.mono low).get.1
  obtain ⟨_,rh,_,rd⟩ := (v.mono low).get.1
  obtain ⟨m,exec,same,next,lp,rp,head_,lower,upper,back⟩ :=
    pull_exec (f.mono held) ⟨_,lh,ld⟩ ⟨_,rh,rd⟩ input
  have operands : Operands addr slot fb tag (outside (mask s.heap A) d x y) l r i j a b p q :=
    ⟨⟨uk,u⟩,⟨vk,v⟩,lhs.upper,rhs.lower,lhs.valid.2,rhs.valid.1⟩
  obtain ⟨t,go,⟨h,out,keep⟩,changed_,pass⟩ := refresh_on m (by rw [same];exact held)
    f.site operands lp rp head_ lower upper
  have size : m.size=s.size := congrArg (fun h => h.keys.card) same
  have off : Disjoint h.keys A := by rw [out.shape,mask_keys];exact Finset.sdiff_disjoint
  exact ⟨t,(Routine.seq_runs 0 (pull.sound 0 exec).1 go).mono (by decide) (max_le le_rfl size.le),
    by rw [same] at changed_;exact changed_,
    ⟨(pass 19 (by decide)).trans next.low,(pass 20 (by decide)).trans next.high,
      (pass 21 (by decide)).trans next.cursor,(pass 22 (by decide)).trans next.nil_⟩,
    (out.ready lhs rhs).mono (restrict keep off),fun j hj => (pass j (by omega)).trans (back _ hj)⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
