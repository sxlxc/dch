module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowRight
import Mathlib.Tactic

/-! Locate the three affected chunks, count their rows and return the left exterior pointer. -/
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

/-- The marker of the target is the owner of the center chunk's last point. -/
def Hit (m : Rows 6) (ticket : Word) (e : Edge) :=
  ∃owner,Linked m ticket 3 owner ∧ Linked m owner 3 e.tag ∧ Linked m e.tag 1 e.cell

def Region (m : Rows 6) (ticket first prior : Word) (n : ℕ) :=
  ∃e z a b i j k,Hit m ticket e ∧ Reach m e k ∧ Segment m e z a j ∧
    Left m z a b first i ∧ prior=b.cell ∧ n=i+j+k

def contact : Note := ops [.read 33 3 1,.read 1 3 1,.read 1 1 0,
  .assignment (.clear 3),.assignment (.constant 0 5),.assignment (.constant 1 6)]
def locate : Code37 := .seq 0 (contact.code 0) (.seq 0 right (.seq 0 chunk optional))

theorem contact_runs (start : Hit s.heap (s.reg 33) e) :
    ∃t,(contact.code 0).Runs s t 12 s.size ∧ fixed s t ∧ Cursor t e (s.reg 4) 0 := by
  obtain ⟨owner,⟨i,x,ptr,rd,first⟩,⟨j,y,own,at_,second⟩,⟨k,z,tag,seen,last⟩⟩ := start
  let t := (((((s.put 1 e.tag).put 0 e.cell).put 3 .nil).put 5 (.scalar 0)).put 6 (.scalar 1))
  have ev : contact.exec s=some t := by
    simp [contact,ops,Script.exec,Atom.exec,Store.put,Assignment.eval,ptr,rd,first,own,
      at_,second,tag,seen,last,t]
  refine ⟨t,(contact.sound 0 ev).1,⟨rfl,?_⟩,rfl,rfl,rfl,rfl,by simp [t,Store.put],by simp [t,Store.put]⟩
  intro i hi
  have ne (j : Fin 37) (lt : j.val<7) : i≠j := fun e => Nat.not_lt_of_ge hi (e.symm ▸ lt)
  simp [t,Store.put,Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 1 (by decide)),
    Function.update_of_ne (ne 3 (by decide)),Function.update_of_ne (ne 5 (by decide)),
    Function.update_of_ne (ne 6 (by decide))]

theorem locate_runs (start : Region s.heap (s.reg 33) front current n) :
    ∃t,locate.Runs s t (22*n+46) s.size ∧ fixed s t ∧
      t.reg 0=current ∧ t.reg 4=front ∧ t.reg 5=.scalar n := by
  obtain ⟨e,z,a,b,i,j,k,hit,next,center,left,rfl,rfl⟩ := start
  obtain ⟨u,one,keep,at_⟩ := contact_runs hit
  obtain ⟨v,_,two,hold,mid⟩ := Reach.run (s:=u) (by rw [keep.1];exact next) at_
  obtain ⟨x,three,same,edge⟩ := Segment.run (s:=v) (by rw [hold.1,keep.1];exact center) mid
  obtain ⟨t,four,held,post⟩ := Left.run (s:=x) (by rw [same.1,hold.1,keep.1];exact left) edge
  have run := Routine.seq_runs 0 one (Routine.seq_runs 0 two (Routine.seq_runs 0 three four))
  have := one.output_size
  have := two.output_size
  have := three.output_size
  obtain ⟨ptr,_,_,handle,num,_⟩ := post
  rw [show 0+k+j+i=i+j+k by omega] at num
  exact ⟨t,run.mono (by omega) (by omega),((keep.trans hold).trans same).trans held,ptr,handle,num⟩

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
