module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowScan
import Mathlib.Tactic

/-! Use one backward pass for a known interior piece or an optional predecessor. -/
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


structure Edge where
  cell : Word
  tag : Word

def empty : Edge := ⟨.nil,.nil⟩

def Cursor (s : Desk) (e : Edge) (front : Word) (amount : ℕ) :=
  s.reg 0=e.cell ∧ s.reg 1=e.tag ∧ s.reg 3=.nil ∧ s.reg 4=front ∧
    s.reg 5=.scalar amount ∧ s.reg 6=.scalar 1

/-- Physical evidence obtained from the two threads, the chunk labels
and the join-delete directory. A segment ends at the next unvisited cell. -/
structure Segment (m : Rows 6) (e z : Edge) (first : Word) (n : ℕ) : Prop where
  read : ∃i is,e.cell=.ptr i ∧ n=(i::is).length ∧
    Trail m e.tag (i::is) z.cell ∧ ∀w,tailWord (i::is) w=first
  exit_ : Peek m z.cell z.tag
  apart : z.tag≠e.tag

variable {e z : Edge} {n : ℕ}

theorem Segment.live (seg : Segment m e z current n) : e.cell≠.nil := by
  obtain ⟨i,_,eq,_⟩ := seg.read
  rw [eq];simp

theorem Segment.run (seg : Segment s.heap e z current n) (input : Cursor s e front amount) :
    ∃t,chunk.Runs s t (22*n+4) s.size ∧ fixed s t ∧ Cursor t z current (amount+n) := by
  obtain ⟨i,is,ptr,rfl,path,first⟩ := seg.read
  obtain ⟨now,tag,zero,left,cnt,unit⟩ := input
  have st : State s (.ptr i) (s.reg 2) front amount :=
    ⟨now.trans ptr,rfl,zero,left,cnt,unit⟩
  obtain ⟨t,run,held,done_,word⟩ := chunk_runs path seg.exit_ seg.apart st tag
  rw [first] at done_
  exact ⟨t,run,held,done_.1,word,done_.2.2⟩

def skip : Note := assign (.copy 0 0)
def optional : Code37 := .branch (.equal 0 3) (skip.code 0) chunk

inductive Left (m : Rows 6) (e : Edge) (front : Word) : Edge → Word → ℕ → Prop
  | absent (off : e.cell=.nil) : Left m e front e front 0
  | present {z : Edge} {first n} (ok : Segment m e z first n) : Left m e front z first n

theorem skip_runs (s : Desk) : (skip.code 0).Runs s s 1 s.size := by
  have ev : skip.exec s=some s := by
    simp [skip,assign,Script.exec,Atom.exec,Assignment.eval,Store.put]
  exact (skip.sound 0 ev).1

theorem Left.run (left : Left s.heap e front z current n) (input : Cursor s e front amount) :
    ∃t,optional.Runs s t (22*n+5) s.size ∧ fixed s t ∧ Cursor t z current (amount+n) := by
  cases left with
  | absent off =>
    have test : (Comparison.equal 0 3).target s=some true := by
      simp [Comparison.target,input.1,input.2.2.1,off]
    exact ⟨s,(Routine.branch_runs (P:=skip.code 0) (Q:=chunk) test (skip_runs s)).mono
      (by decide) (max_le le_rfl le_rfl),⟨rfl,fun _ _ => rfl⟩,input⟩
  | present seg =>
    have test : (Comparison.equal 0 3).target s=some false := by
      simp [Comparison.target,input.1,input.2.2.1,seg.live]
    obtain ⟨t,go,kept,end_⟩ := seg.run input
    exact ⟨t,(Routine.branch_runs (P:=skip.code 0) (Q:=chunk) test go).mono le_rfl (max_le le_rfl le_rfl),kept,end_⟩

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
