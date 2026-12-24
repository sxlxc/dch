module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowMark
import Mathlib.Tactic

/-! Use the reversed arc stack to label each point with its actual final owner in one traversal. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

theorem stampAll_runs (s : Desk) (ok : Layout book w frame s) (on_ : Guard s)
    (src : Stack c w (s.reg 0) ps)
    (all_ : ∀p∈ps,Origin c g frame p ∧ g p∈book) :
    ∃t k,stampAll.Runs s t (13*ps.length+1) s.size ∧ Layout k w frame t ∧
      Mark g ps (s.reg 8) book k ∧ Held s t ∧ Guard t := by
  induction ps generalizing s book with
  | nil =>
    have stop : test.target s=some false := by rw [on_.2,show s.reg 0=.nil from src];rfl
    exact ⟨s,book,Routine.while_done stop,ok,⟨rfl,by simp⟩,fun _ _ => rfl,on_⟩
  | cons p ps ih =>
    have go : test.target s=some true := by
      obtain ⟨_,_,ptr,_⟩ := src
      rw [on_.2,ptr];rfl
    obtain ⟨addr,here⟩ := all_ p List.mem_cons_self
    obtain ⟨u,row,run,after,rd,held,guard_,tail⟩ := stamp_runs ok on_ src addr here
    obtain ⟨t,k,loop,done_,edited,same,last⟩ := ih u after guard_ tail
      (fun q m => let ⟨loc,hit⟩ := all_ q (List.mem_cons_of_mem _ m)
                  ⟨loc,Finmap.mem_insert.mpr (.inr hit)⟩)
    rw [held 8 (by decide)] at edited
    have full := Routine.while_step (reg:=0) go run loop
    have := run.output_size
    rw [List.length_cons]
    exact ⟨t,k,full.mono (by omega) (by omega),done_,Mark.prepend rd edited,held.trans same,last⟩


def Reports (c : Config) (w : Rows 6) : Word → List Piece → Prop
  | a,[] => a=.nil
  | a,b::bs => ∃i row,a=.ptr i ∧ w.lookup i=some row ∧
    Stack c w (row 1) b.points.reverse ∧ Reports c w (row 0) bs

def saved (s t : Desk) := ∀i : Fin 37, 5 ≤ i.val → i ≠ 8 → t.reg i=s.reg i

def openOne : Note := .seq (ops [.read 0 0 4,.read 0 1 0,.read 0 1 1,.read 1 3 8]) flag
def closeOne : Note := .seq (assign (.copy 4 0)) flag
def writeOne : Code37 := .seq 0 (openOne.code 0) (.seq 0 stampAll (closeOne.code 0))

theorem openOne_runs (ok : Layout book w frame s) (on_ : Guard s)
    (src : Reports c w (s.reg 0) (piece::pieces_))
    (addr : Origin c g frame piece.last) :
    ∃u,(openOne.code 0).Runs s u 11 s.size ∧ Layout book w frame u ∧
      Stack c w (u.reg 0) piece.points.reverse ∧ Reports c w (u.reg 4) pieces_ ∧
      u.reg 8=.ptr (g piece.last) ∧ Guard u ∧ saved s u := by
  obtain ⟨i,v,ptr,rd,stack,rest⟩ := src
  have head : piece.points.reverse.head?=some piece.last := by
    rw [List.head?_reverse];exact piece.endpoint
  obtain ⟨ys,eq⟩ := List.head?_eq_some_iff.mp head
  obtain ⟨x,item,arg,hit,line,_⟩ := (show Stack c w (v 1) (piece.last::ys) from eq ▸ stack)
  obtain ⟨r,cell,ref⟩ := addr
  let u := (((s.put 4 (v 0)).put 0 (v 1)).put 1
    (incidence c piece.last)).put 8 (.ptr (g piece.last))
  have ev : (ops [.read 0 0 4,.read 0 1 0,.read 0 1 1,.read 1 3 8]).exec s=some u := by
    simp [ops,Script.exec,Atom.exec,Store.put,ptr,ok.saved rd,arg,ok.saved hit,
      line,incidence,ok.resident cell,ref,u]
  obtain ⟨test_,guard_⟩ := marked_exec u on_.1
  have run : openOne.exec s=some (marked u) := by rw [openOne,Script.exec,ev];exact test_
  refine ⟨_,(openOne.sound 0 run).1,⟨ok.heap,ok.apart,ok.dis⟩,stack,rest,rfl,guard_,?_⟩
  intro i lo off
  have ne (j : Fin 37) (lt : j.val<5) : i≠j := fun e => Nat.not_lt_of_ge lo (e.symm ▸ lt)
  simp [u,marked,Store.put,Function.update_of_ne off,Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)),Function.update_of_ne (ne 2 (by decide)),
    Function.update_of_ne (ne 4 (by decide))]

theorem writeOne_runs (ok : Layout book w frame s) (on_ : Guard s)
    (src : Reports c w (s.reg 0) (piece::pieces_))
    (live : ∀p∈piece.points,Origin c g frame p ∧ g p∈book) :
    ∃t k,writeOne.Runs s t (13*piece.points.length+20) s.size ∧
      Layout k w frame t ∧ Mark g piece.points.reverse (.ptr (g piece.last)) book k ∧
      Reports c w (t.reg 0) pieces_ ∧ Guard t ∧ saved s t := by
  obtain ⟨u,go,mid,pts,rest,tag,test_,keep⟩ :=
    openOne_runs ok on_ src (live _ piece.last_mem).1
  obtain ⟨v,k,run,out,edit,held,stop⟩ :=
    stampAll_runs u mid test_ pts (fun p hp => live p (List.mem_reverse.mp hp))
  rw [tag] at edit
  let z := v.put 0 (v.reg 4)
  have zero : v.reg 3=.nil := stop.1
  obtain ⟨test__,guard_⟩ := marked_exec z zero
  have ev : closeOne.exec v=some (marked z) := by
    simp [closeOne,assign,Script.exec,Atom.exec,Assignment.eval,z] at test__ ⊢
    exact test__
  have full := Routine.seq_runs 0 go (Routine.seq_runs 0 run (closeOne.sound 0 ev).1)
  have := go.output_size
  have := run.output_size
  refine ⟨_,k,full.mono (by rw [List.length_reverse,show closeOne.cost=4 from rfl];omega)
    (by omega),⟨out.heap,out.apart,out.dis⟩,edit,?_,guard_,?_⟩
  · change Reports _ _ (v.reg 4) _
    rw [held 4 (by decide)];exact rest
  intro i lo off
  have ne (j : Fin 37) (lt : j.val<5) : i≠j := fun e => Nat.not_lt_of_ge lo (e.symm ▸ lt)
  simp only [z,marked,Store.put,Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 2 (by decide))]
  exact (held i (by omega)).trans (keep i lo off)

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
