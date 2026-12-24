module

public import DCH.Hull.ChartSlotGrovePacket
public import DCH.Hull.ChartSlotGroveTables
public import DCH.JoinDelete.ReplyForward
import Mathlib.Tactic

/-! The pending joins above the two executed calls keep their physical return pointers and the chosen child line sets. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


/-- A path ordered from the outermost parent to the pair that just returned.
Indices at the lower end are the operands required by the next caller. -/
inductive Stack (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (L : Rows 9) :
    Rows 9 → ℕ → Merger.Physical.Cell → Word → Finset Point →
    Rows 9 → ℕ → Merger.Physical.Cell → Word → Finset Point → ℕ → Prop
  | done {H : Rows 9} {node : ℕ} {x : Merger.Physical.Cell} {w : Word} {S : Finset Point} :
      Stack hs ranks d p L H node x w S H node x w S 0
  | push {H K : Rows 9} {j n : ℕ} {z : Merger.Physical.Cell} {w back : Word} {T : Finset Point}
      (v : Layer hs ranks d p H) (current : Dormant v L w)
      (tail : Stack hs ranks d p L v.prior v.nodeOf v.z (.ptr v.y.addr) v.chosen.lines
        K j z back T n) :
      Stack hs ranks d p L H v.root v.x w v.lines K j z back T (n+1)

theorem Reached.stack (path : Reached hs ranks d p K H node x n J w e S)
    (done_ : e.Complete s t L) :
    Stack hs ranks d p L H node x w S e.heap e.scene.root e.scene.x e.back e.scene.lines n := by
  induction path with
  | halt => exact .done
  | push v _ more back next_ path ih =>
    exact .push v (dormant v more back next_ path done_) (ih done_)

variable {back : Word}

theorem Stack.empty (path : Stack hs ranks d p L H node x w S K j z back T 0) :
    back=w ∧ T=S ∧ K=H ∧ j=node ∧ z=x := by
  cases path
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Stack.pop (path : Stack hs ranks d p L H node x w S K j z back T (n+1)) :
    ∃J,∃v : Layer hs ranks d p J,∃ptr,
      Stack hs ranks d p L H node x w S J v.root v.x ptr v.lines n ∧
      Dormant v L ptr ∧ back=.ptr v.y.addr ∧ T=v.chosen.lines ∧
      K=v.prior ∧ j=v.nodeOf ∧ z=v.z := by
  induction n generalizing H node x w S with
  | zero =>
    cases path with
    | push v top tail =>
      exact ⟨_,v,_,.done,top,tail.empty⟩
  | succ n ih =>
    cases path with
    | push v top tail =>
      obtain ⟨J,u,ptr,path',rest⟩ := ih tail
      exact ⟨J,u,ptr,.push v top path',rest⟩

theorem Stack.charges (path : Stack hs ranks d p L H node x w S K j z back T n)
    (seen : p∈UpperChain T) :
    ∃xs : List (Finset Point),xs.length=n ∧ JoinDelete.ReplyPath.Pending p xs S T := by
  induction path with
  | done => exact ⟨[],rfl,.bottom seen⟩
  | push v top tail ih =>
    obtain ⟨xs,size,paid⟩ := ih seen
    have sub : v.chosen.lines⊆v.lines := by rw [←v.sides];exact Finset.subset_union_left
    exact ⟨_::xs,congrArg Nat.succ size,.caller v.hit sub paid⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
