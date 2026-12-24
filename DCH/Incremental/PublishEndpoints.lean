module

public import DCH.Incremental.PatchMachine
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Publish the new neighbor handle at each surviving end of a cut.
The optional endpoint is read through its old resident handle, so the
outer adjacency and the endpoint's original coordinates are preserved. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine
open IntervalTree.BTree.Addressed.DirectoryMachine (row)
open scoped Classical

def withFields (s : Work) (p : Point) (l r : Word) :=
  ((((s.put 0 (s.reg 20)).put 12 (.scalar p.1)).put 13 (.scalar p.2)).put 14 l).put 3 r

theorem withFields_high (s : Work) (p l r) (i : Fin 26) (hi : 20 ≤ i.val) :
    (withFields s p l r).reg i=s.reg i := by
  have e0 : i≠0 := by omega
  have e3 : i≠3 := by omega
  have e12 : i≠12 := by omega
  have e13 : i≠13 := by omega
  have e14 : i≠14 := by omega
  simp [withFields,Store.put,e0,e3,e12,e13,e14]

def editEnd (side : Bool) : Routine 26 4 := .seq 0 ((setupEnd side).code 0) (publishOne false)
def putEnd (side : Bool) : Routine 26 4 := .seq 0 ((assign (.clear 15) : WorkCode).code 0)
  (.branch (.equal (slot side) 15) (.skip 26 4) (editEnd side))

theorem putEnd_runs {ids read t} (s : Work) (p : Point) (side : Bool) (o : Option Nbr) (chain : Chain s.heap ids read t)
    (root_ : s.reg 20=root t) (target : Handle ids read (s.reg (slot side)) o) (pivot_ : Links ids read (s.reg 23) (some p)) :
    ∃ u w js g,(putEnd side).Runs s u (insertionRate*(t.depth+1)+44) (s.size+2) ∧
      u.reg 20=root w ∧ Change s.heap ids read t u.heap js g w ∧ contents g w=patchTree side p (contents read t) o ∧
      js.card ≤ ids.card+1 ∧ EndHeld s u := by
  let b := s.put 15 .nil
  have init := ((assign (.clear 15) : WorkCode).sound 0 (show _=some b from rfl)).1
  have bz : b.reg 15=.nil := rfl
  have side_ : b.reg (slot side)=s.reg (slot side) := by cases side <;> rfl
  have stay : EndHeld s b := by
    intro j hj
    exact Function.update_of_ne (show j≠15 by omega) ..
  cases o with
  | none =>
    have zero : s.reg (slot side)=.nil := target
    have test : (Comparison.equal (slot side) 15).target b=some true := by simp [Comparison.target,side_,zero,bz]
    have skip_ := Routine.branch_runs (Q:=editEnd side) test (Routine.skip_runs b)
    exact ⟨b,t,ids,read,(Routine.seq_runs 0 init skip_).mono (by change 1+1+(0+1)≤_;omega)
      (by change max s.size (max s.size s.size)≤s.size+2;omega),root_,Change.refl chain,rfl,Nat.le_succ _,stay⟩
  | some v =>
    obtain ⟨⟨a,am,ptr⟩,value⟩ := target
    have av : read (.ptr a)=v := ptr ▸ value
    obtain ⟨l,r,rd,ll,rr⟩ := chain.catalog a am
    rw [av] at rd ll rr
    let prev := if side then l else s.reg 23
    let next := if side then s.reg 23 else r
    let z := withFields b v.point prev next
    have bptr : b.reg (slot side)=.ptr a := side_.trans ptr
    have prep : (setupEnd side).exec b=some z := by
      cases side <;> simp [slot] at ptr <;> simp [setupEnd,slot,ops,Script.exec,Atom.exec,Assignment.eval,
        ptr,rd,prev,next,z,withFields,b,Store.put,row]
    have pcoord : (patched side p v).point=v.point := by cases side <;> rfl
    have pl : Links ids read (z.reg 14) (patched side p v).prev := by cases side <;> first | exact ll | exact pivot_
    have pr : Links ids read (z.reg 3) (patched side p v).next := by cases side <;> first | exact rr | exact pivot_
    have px : z.reg 12=.scalar (patched side p v).point.1 := pcoord ▸ rfl
    have py : z.reg 13=.scalar (patched side p v).point.2 := pcoord ▸ rfl
    obtain ⟨u,w,js,g,run,rt,rep,model,cap,_,held⟩ := publishOne_runs z (patched side p v) chain false root_ px py pl pr
    have test : (Comparison.equal (slot side) 15).target b=some false := by simp [Comparison.target,bptr,bz]
    have edit := Routine.seq_runs 0 ((setupEnd side).sound 0 prep).1 run
    have all_ := Routine.seq_runs 0 init (Routine.branch_runs (P:=Routine.skip 26 4) test edit)
    refine ⟨u,w,js,g,all_.mono ?_ ?_,rt,rep,model,cap,?_⟩
    · cases side <;> change 1+1+(10+1+(insertionRate*(t.depth+1)+26)+1)≤_ <;> omega
    · change max s.size (max s.size (max s.size (s.size+2)))≤s.size+2;omega
    · intro j hj
      exact (held j hj).trans ((withFields_high b _ _ _ j (by omega)).trans (stay j hj))

end DCH.Incremental.NeighborPayload
