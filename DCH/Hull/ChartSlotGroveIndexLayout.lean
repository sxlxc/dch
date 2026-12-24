module

public import DCH.Hull.ChartSlotGroveIndexRoute
import Mathlib.Tactic

/-! A physical rooted index. Equality of concrete pointers identifies the correct anchor tables for every pending frame. -/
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


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

namespace Prepare.Operand.Index
open Upward (flag flag_runs live checked guard activation reports)
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}


def Edge (H : Rows 9) (i : ℕ) (f : Fin 9) (j : ℕ) :=
  FingerTree.Code.read H i f=some (.ptr j)

inductive Layout (H : Rows 9) : ℕ → Prop
  | tip {root : ℕ} {A : List Merger.Physical.Cell} (rows : Thread H root A)
      (bottom : ∀x∈A,FingerTree.Code.read H x.addr 5=some .nil) : Layout H root
  | fork {root child dir i j l r : ℕ} {A B P Q : List Merger.Physical.Cell}
      (below : Edge H root 3 child) (address : Edge H child 0 dir)
      (left : Edge H child 3 i) (right : Edge H child 4 j)
      (lhs : Edge H dir 3 l) (rhs : Edge H dir 4 r)
      (source₁ : Thread H l P) (source₂ : Thread H r Q)
      (input₁ : Thread H i A) (input₂ : Thread H j B)
      (links : Anchors H P Q A B)
      (first : Layout H i) (second : Layout H j) : Layout H root

open Merger.Physical.SourceSplice (Extends.read)

theorem Layout.extend (old : Layout H node) (ex : Extends H K) : Layout K node := by
  induction old with
  | tip rows bottom =>
    exact .tip (rows.extend ex) fun x hx => Merger.Physical.SourceSplice.Extends.read ex (bottom x hx)
  | fork below address left right lhs rhs source₁ source₂ input₁ input₂ links _ _ a b =>
    let copy {i f j} (prior : Edge H i f j) : Edge K i f j :=
      Merger.Physical.SourceSplice.Extends.read ex prior
    refine .fork (copy below) (copy address) (copy left) (copy right) (copy lhs) (copy rhs)
      (source₁.extend ex) (source₂.extend ex) (input₁.extend ex) (input₂.extend ex) ?_ a b
    intro d x hx
    obtain ⟨y,hy,pt,ref⟩ := links d x hx
    exact ⟨y,hy,pt,Merger.Physical.SourceSplice.Extends.read ex ref⟩

theorem same_cells (before : Thread H node A) (after_ : Thread H node B) : A=B := by
  have heads := Option.some.inj ((Wire.thread_head before).symm.trans (Wire.thread_head after_))
  have names := ForkPath.Borrowed.Compact.same_ids before.cells after_.cells heads
  clear heads
  replace before := before.cells
  replace after_ := after_.cells
  induction A generalizing B with
  | nil => exact (List.map_eq_nil_iff.mp names.symm).symm
  | cons x A ih =>
    cases B with
    | nil => contradiction
    | cons y B =>
      obtain ⟨addr,tail⟩ := List.cons.inj names
      have one := Merger.Physical.SourceSplice.Chain.hasPayload before List.mem_cons_self
      have two := Merger.Physical.SourceSplice.Chain.hasPayload after_ List.mem_cons_self
      have pt := Merger.Physical.SourceSplice.shell_same one two addr
      have base : x.base=y.base := Word.ptr.inj (Option.some.inj
        ((show Wire.word H y.addr 0=some (.ptr x.base) by rw [←addr];exact one.1).symm.trans two.1))
      have same : x=y := by cases x;cases y;simp_all only
      exact congrArg₂ List.cons same (ih tail before.tail after_.tail)

theorem Edge.equal {k : ℕ} {f : Fin 9} (one : Edge K i f j) (other : Edge H i f k)
    (ext : Extends H K) : j=k :=
  Word.ptr.inj (Option.some.inj (one.symm.trans (Merger.Physical.SourceSplice.Extends.read ext other)))

theorem Layout.step (active : Layout K v.root) (ext : Extends H K) :
    Old v ∧ Layout K v.nodeOf := by
  cases active with
  | tip rows bottom =>
    have same := same_cells rows (v.pair.parent.level.extend ext)
    have hit := bottom v.x (same.symm ▸ v.top)
    exact False.elim (by cases hit.symm.trans (Merger.Physical.SourceSplice.Extends.read ext v.fromTop))
  | @fork _ child dir i j l r A B P Q below address left right lhs rhs source₁ source₂ input₁ input₂ links first second =>
    have child_ := below.equal (k:=v.child) (Option.map_eq_some_iff.mpr ⟨_,v.pair.parent.data,rfl⟩) ext
    subst child
    have dir_ := address.equal (k:=v.pair.fork.childDir)
      (Option.map_eq_some_iff.mpr ⟨_,v.pair.lowerLevel.data,rfl⟩) ext
    have i_ := left.equal (k:=v.leftNode) (Option.map_eq_some_iff.mpr ⟨_,v.pair.lowerLevel.data,rfl⟩) ext
    have j_ := right.equal (k:=v.rightNode) (Option.map_eq_some_iff.mpr ⟨_,v.pair.lowerLevel.data,rfl⟩) ext
    subst dir i j
    have ready := v.pair.lower_ready
    have l_ := lhs.equal ready.roots.leftHeader ext
    have r_ := rhs.equal ready.roots.rightHeader ext
    subst l r
    have p_ := same_cells source₁ (ready.roots.leftSource.extend ext)
    have q_ := same_cells source₂ (ready.roots.rightSource.extend ext)
    have a_ := same_cells input₁ (v.lhs.current.thread.extend (v.pair.extends_.trans ext))
    have b_ := same_cells input₂ (v.rhs.current.thread.extend (v.pair.extends_.trans ext))
    subst P Q A B
    refine ⟨?_,by unfold Layer.nodeOf;split <;> assumption⟩
    intro e x hx
    obtain ⟨y,hy,pt,ref⟩ := links e x hx
    have present : x.addr∈H.keys := by
      cases e with
      | false => exact ready.roots.leftSource.cells.live _ (List.mem_map_of_mem hx)
      | true => exact ready.roots.rightSource.cells.live _ (List.mem_map_of_mem hx)
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp present
    refine ⟨y,hy,pt,?_⟩
    rw [Wire.word,FingerTree.Code.read,ext _ _ rd] at ref
    rw [Wire.word,FingerTree.Code.read,rd]
    exact ref

end Prepare.Operand.Index

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
