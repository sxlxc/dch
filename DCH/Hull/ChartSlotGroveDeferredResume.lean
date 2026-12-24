module

public import DCH.Hull.ChartSlotGroveDeferredScan
import Mathlib.Tactic

/-! After a nested replacement the cursor takes the returned head, or the saved successor if the packet was empty. When the erased cell was first, update the beginning of the result interval. -/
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

def resumed (s : Machine) :=
  let x := if s.reg 0=s.reg 1 then s.reg 33 else s.reg 0
  guarded ((s.put 0 x).put 35 (if s.reg 35=s.reg 36 then x else s.reg 35))

theorem resume_exec (s : Machine) : resume.exec s=some (resumed s) ∧ Guard (resumed s) := by
  let x := if s.reg 0=s.reg 1 then s.reg 33 else s.reg 0
  let u := (s.put 0 x).put 35 (if s.reg 35=s.reg 36 then x else s.reg 35)
  refine ⟨?_,(guarded_exec u).2⟩
  by_cases a : s.reg 0=s.reg 1 <;> by_cases b : s.reg 35=s.reg 36 <;>
    simp [resume,resumed,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
      guard_,Store.put,a,b,guarded] <;> split_ifs <;>
      first | rfl | exact congrArg (fun (r : Fin 37 → Word) => some (⟨Function.update
        (Function.update r 6 .nil) 7 _,s.heap⟩ : Machine)) (Function.update_eq_self 35
        (Function.update s.reg 0 (s.reg 33))).symm

theorem resume_ptr (win : Window d p S node (Upward.output s J))
    (after_ : At d J (S.erase p) node (A++(R++B))) (raw : R.map Cell.point=packet S p)
    (succ_ : s.reg 33=head B) :
    (resumed s).reg 0=head (R++B) := by
  change (if s.reg 0=s.reg 1 then s.reg 33 else s.reg 0)=_
  rw [succ_];exact head_after win after_ raw

theorem resume_first (ok : At d H S node ((A++P)++x::B))
    (a : s.reg 35=head (P++x::B)) (b : s.reg 36=.ptr x.addr)
    (ptr : (resumed s).reg 0=head (R++B)) :
    (resumed s).reg 35=head (P++(R++B)) := by
  change (if s.reg 35=s.reg 36 then (resumed s).reg 0 else s.reg 35)=_
  rw [a,b,ptr]
  cases P with
  | nil => simp [head]
  | cons y P =>
    have unique := ok.thread.cells.nodup
    rw [List.append_assoc,List.map_append] at unique
    have ne : head (y::P++x::B)≠.ptr x.addr :=
      start_ne (List.nodup_append.mp unique).2.1 (by simp)
    rw [ite_eq_right ne]
    rfl

def entered (s : Machine) (x : Cell) (B : List Cell) :=
  (((s.put 33 (head B)).put 36 (.ptr x.addr)).put 2 (.ptr x.addr)).put 0 (.ptr x.base)

theorem beginCall_runs
    (st : Scanning hs ranks d node frame L A P (x::X) B l s H m mate) (same : Same s u) :
    let t := entered u x (X++B)
    (beginCall.code 0).Runs u t 8 u.size ∧ Descent.Ready t H mate m frame ∧
      t.reg 0=.ptr (d.base x.point) ∧ t.reg 2=.ptr x.addr := by
  obtain ⟨r,rd,b,val⟩ := st.nextCell
  have id := st.family.current.hull.handles x (by simp)
  rw [←id] at b
  have pos : u.reg 0=.ptr x.addr := (same.2 _ (.inl rfl)).trans st.pos
  have ev : beginCall.exec u=some (entered u x (X++B)) := by
    simp [beginCall,entered,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,pos,
      same.1,rd,b,val]
  have rel : Slot.Release m (u.reg 25) := by rw [same.2 _ (.inr (by decide))];exact st.ok.release
  exact ⟨(beginCall.sound 0 ev).1,⟨same.1.trans st.ok.heap,st.ok.dis,st.ok.packed_,rel⟩,
    congrArg Word.ptr id,rfl⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
