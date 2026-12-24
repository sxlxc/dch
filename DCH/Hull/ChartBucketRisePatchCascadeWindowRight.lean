module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowSegment
import Mathlib.Tactic

/-! Locate and count the following chunk by a single right link and its owner marker. -/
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

open Merger.Physical.SourceSplice (nextAt)
variable {m : Rows 6} {current wanted front stop outside : Word} {amount : ℕ}
  {is : List ℕ} {i : ℕ} {u : Desk}


variable {e z : Edge} {n : ℕ}

def Linked (m : Rows 6) (a : Word) (f : Fin 6) (b : Word) :=
  ∃i v,a=.ptr i ∧ m.lookup i=some v ∧ v f=b

/-- The first point in the right neighbor carries its last owner's address.
That owner's pin locates the far end of the backward traversal. -/
structure Reach (m : Rows 6) (e : Edge) (n : ℕ) : Prop where
  next : ∃first,Linked m e.cell 1 first ∧
    ((first=.nil ∧ n=0) ∨
      ∃z i,first=.ptr i ∧ Tag m i z.tag ∧ Linked m z.tag 1 z.cell ∧ Segment m z e first n)

def readNext : Note := .atom (.read 0 1 2)
def jump : Note := .seq (assign (.copy 2 0)) (.seq fetch (.atom (.read 1 1 0)))
def descend : Code37 := .seq 0 (jump.code 0) chunk
def chooseNext : Code37 := .branch (.equal 2 3) (skip.code 0) descend
def right : Code37 := .seq 0 (readNext.code 0) chooseNext

theorem jump_runs (input : Cursor s e front amount) (ptr : s.reg 2=.ptr i)
    (word : Tag s.heap i z.tag) (occ : Linked s.heap z.tag 1 z.cell) :
    ∃u,(jump.code 0).Runs s u 14 s.size ∧ fixed s u ∧ Cursor u z front amount := by
  obtain ⟨a,b,d,j,lo,base,card,line,owner,rd,f,g',h,k,l,n,o,r,eq⟩ := word
  obtain ⟨t,v,at_,hit,ex⟩ := occ
  let u := ((s.put 0 (.ptr i)).put 1 z.tag).put 0 z.cell
  have ev : jump.exec s=some u := by
    simp [jump,assign,fetch,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,u,ptr,
      rd,f,g',h,k,l,n,o,r,eq,at_,hit,ex]
  refine ⟨u,(jump.sound 0 ev).1,⟨rfl,?_⟩,rfl,rfl,input.2.2⟩
  intro x hx
  have ne (j : Fin 37) (lo : j.val<7) : x≠j := fun e => Nat.not_lt_of_ge hx (e.symm ▸ lo)
  simp [u,Store.put,Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 1 (by decide))]

theorem Reach.run (path : Reach s.heap e n) (input : Cursor s e front amount) :
    ∃t first,right.Runs s t (22*n+22) s.size ∧ fixed s t ∧ Cursor t e first (amount+n) := by
  obtain ⟨first,⟨i,v,at_,hit,eq⟩,rest⟩ := path.next
  let u := s.put 2 first
  have ev : readNext.exec s=some u := by
    simp [readNext,Script.exec,Atom.exec,Store.put,u,input.1,at_,hit,eq]
  have command := (readNext.sound 0 ev).1
  have step : fixed s u := by
    refine ⟨rfl,?_⟩
    intro j lo
    simp [u,Store.put,Function.update_of_ne (by intro e;subst j;revert lo;decide : j≠2)]
  have start : Cursor u e front amount := ⟨input.1,input.2.1,input.2.2⟩
  rcases rest with ⟨rfl,rfl⟩|⟨z,a,rfl,marker,owner,seg⟩
  · have yes : (Comparison.equal 2 3).target u=some true := by
      simp [Comparison.target,u,Store.put,input.2.2.1]
    have go := Routine.branch_runs (P:=skip.code 0) (Q:=descend) yes (skip_runs u)
    exact ⟨u,front,(Routine.seq_runs 0 command go).mono (by decide)
      (max_le le_rfl (max_le le_rfl le_rfl)),step,start⟩
  have no : (Comparison.equal 2 3).target u=some false := by
    simp [Comparison.target,u,Store.put,input.2.2.1]
  obtain ⟨v,go,held,land⟩ := jump_runs start rfl marker owner
  obtain ⟨t,loop,same,done_⟩ := Segment.run (s:=v) (by rw [held.1];exact seg) land
  have full := Routine.seq_runs 0 command
    (Routine.branch_runs (P:=skip.code 0) (Q:=descend) no (Routine.seq_runs 0 go loop))
  have := go.output_size
  refine ⟨t,_,full.mono (by rw [show readNext.cost=1 from rfl];omega)
    (max_le le_rfl (max_le le_rfl (max_le le_rfl this))),step.trans (held.trans same),done_⟩

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
