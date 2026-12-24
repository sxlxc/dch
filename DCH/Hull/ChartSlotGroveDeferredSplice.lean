module

public import DCH.Hull.ChartSlotGroveDeferredProbe
import Mathlib.Tactic

/-! Splicing a returned interval preserves all addresses outside the erased position. The empty report uses the old successor. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open Merger.Physical (Cell head)
open Merger.Physical.SourceSplice (Thread)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program Ready)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

open Merger.Physical.SourceSplice (firstWord headAddr ptr)

theorem distinct (old : At d H S node X) : (X.map Cell.point).Nodup := by
  rw [old.hull.points]
  exact (upperChain_increasing S).imp fun lt eq => lt.ne (congrArg Prod.fst eq)

theorem identify (nd : (X.map Cell.point).Nodup) (a : A⊆X) (b : B⊆X)
    (same : A.map Cell.point=B.map Cell.point) : A=B := by
  induction A generalizing B with
  | nil => exact (List.map_eq_nil_iff.mp same.symm).symm
  | cons x A ih =>
    cases B with
    | nil => contradiction
    | cons y B =>
      obtain ⟨eq,tail⟩ := List.cons.inj same
      exact congrArg₂ List.cons (List.inj_on_of_nodup_map nd (a List.mem_cons_self)
        (b List.mem_cons_self) eq) (ih (fun _ h => a (.tail _ h)) (fun _ h => b (.tail _ h)) tail)

theorem erase_interval (before : At d H S node (A++x::B))
    (after_ : At d J (S.erase x.point) node Y)
    (remain : ∀y∈A++x::B,y.point≠x.point → y∈Y) :
    ∃R,Y=A++(R++B) ∧ R.map Cell.point=packet S x.point := by
  have puncture : JoinDelete.Removal (fun _ => true) S (S.erase x.point) x.point :=
    ⟨Finset.erase_subset ..,by simp,fun _ h ne _ => Finset.mem_erase.mpr ⟨ne,h⟩⟩
  have shape : UpperChain S=A.map Cell.point++x.point::B.map Cell.point :=
    by rw [←before.hull.points,List.map_append,List.map_cons]
  have order := after_.hull.points.trans (puncture.splice shape)
  rw [List.append_assoc] at order
  obtain ⟨U,V,split_,left,right⟩ := List.map_eq_append_iff.mp order
  obtain ⟨R,W,rfl,raw,tail⟩ := List.map_eq_append_iff.mp right
  have old := distinct before
  rw [List.map_append,List.map_cons] at old
  have new_ := distinct after_
  have a : A⊆Y := by
    intro y hy
    exact remain y (List.mem_append_left _ hy) ((List.nodup_append.mp old).2.2 _
      (List.mem_map_of_mem hy) _ List.mem_cons_self)
  have b : B⊆Y := by
    intro y hy
    exact remain y (List.mem_append_right _ (.tail _ hy)) fun eq =>
      (List.nodup_cons.mp (List.nodup_append.mp old).2.1).1 (List.mem_map.mpr ⟨_,hy,eq⟩)
  subst Y
  have lhs := identify new_ (fun _ h => List.mem_append_left _ h) a left
  have rhs := identify new_ (fun _ h => List.mem_append_right _ (List.mem_append_right _ h)) b tail
  exact ⟨R,by rw [lhs,rhs],raw⟩

theorem start_ne (nd : ((X++B).map Cell.addr).Nodup) (ne : X≠[]) :
    head (X++B)≠head B := by
  rw [List.map_append] at nd
  cases X with
  | nil => contradiction
  | cons x X =>
    cases B with
    | nil => simp [head]
    | cons y Y =>
      exact fun eq => (List.nodup_append.mp nd).2.2 _ List.mem_cons_self _
        List.mem_cons_self (Word.ptr.inj eq)

theorem head_after (win : Window d p S node (Upward.output t J))
    (after_ : At d J (S.erase p) node (A++(R++B)))
    (raw : R.map Cell.point=packet S p) :
    (if t.reg 0=t.reg 1 then head B else t.reg 0)=head (R++B) := by
  obtain ⟨P,X,Q,th,pts,_,lo,hi⟩ := win.rows
  change t.reg 0=firstWord X (headAddr Q) at lo
  change t.reg 1=ptr (headAddr Q) at hi
  have same := Prepare.Operand.Index.same_cells after_.thread th
  have nd := distinct after_
  have here : X⊆A++(R++B) := by rw [same];simp
  have eq := identify nd here
    (b:=fun _ h => List.mem_append_right _ (List.mem_append_left _ h)) (pts.trans raw.symm)
  subst X
  have st : ptr (headAddr Q)=head Q := by cases Q <;> rfl
  rw [st] at hi
  rw [lo,hi]
  cases R with
  | nil => simp [firstWord,st]
  | cons y Y =>
    have unique := th.cells.nodup
    rw [List.append_assoc,List.map_append] at unique
    have ne : head (y::Y)≠head Q :=
      start_ne (List.nodup_append.mp unique).2.1 (by simp)
    rw [firstWord,ite_eq_right (List.cons_ne_nil _ _),ite_eq_right ne]
    rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
