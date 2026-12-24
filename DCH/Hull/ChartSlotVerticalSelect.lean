module

public import DCH.Hull.ChartSlotVerticalPerform
import Mathlib.Tactic

/-! Select the child side by comparing actual node addresses. The side and locator passed to the merger are recovered from the stored parent and child, with no search for a point. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

variable {d : JoinDelete.Physical.Directory} {p : Point} {a slot : ℕ}

def inspectEdge : Fragment := ops [.read 4 3 6,.read 2 2 7]
def isLeft : Comparison 37 := .equal 6 7

structure Arguments (H : Rows 9) (d : JoinDelete.Physical.Directory) (p : Point)
    (a slot leaf last : ℕ) (side : Bool) (t : Machine) : Prop where
  parent : t.reg 3=.ptr slot
  node : t.reg 4=.ptr a
  child : t.reg 2=.ptr last
  source : FingerTree.Code.read H last 2=some (.ptr leaf)
  edge : FingerTree.Code.read H a (if side then 4 else 3)=some (.ptr leaf)
  locator : ∃loc dir b x,t.reg 0=.ptr loc ∧ t.reg 9=.ptr dir ∧
    FingerTree.Code.read H slot 3=some (.ptr loc) ∧
    FingerTree.Code.read H a 0=some (.ptr dir) ∧
    FingerTree.Code.read H loc 8=some (.ptr dir) ∧
    FingerTree.Code.read H loc 0=some (.ptr b) ∧
    FingerTree.Code.read H b 0=some (.scalar x)
  shell : FingerTree.Code.read H slot 0=some (.ptr (d.base p))
  packet : ForkPath.Packet d H [] (t.reg 1)
  detached : ForkPath.Detached d H p last
  token : FingerTree.Code.read H last 4=some (.ptr slot)
  below : FingerTree.Code.read H slot 5=some (.ptr last)

theorem ReturnStack.end_ (stack : ReturnStack H base node i n leaf last) :
    Occurrence H base leaf last := by
  induction stack with
  | here at_ => exact at_
  | more _ _ _ _ _ _ rec_ => exact rec_

theorem inspectEdge_runs (ok : Ready t K mate m frame)
    (gone : Popped d p H K node i n leaf last s) (call : Call K s t a slot)
    (at_ : Occurrence K (d.base p) a slot) (portal : Portal K a slot leaf)
    (down : FingerTree.Code.read K slot 5=some (.ptr last))
    (up : FingerTree.Code.read K last 4=some (.ptr slot)) :
    ∃u side,(inspectEdge.code 0).Runs t u 4 t.size ∧ t.heap=u.heap ∧
      isLeft.target u=some (!side) ∧ Arguments K d p a slot leaf last side u ∧
      ∀r : Fin 37,r≠6 → r≠7 → u.reg r=t.reg r := by
  obtain ⟨loc,dir,b,x,side,tag,directory,back,ptr,coord,edge⟩ := portal
  have handle := Option.some.inj (call.locator.symm.trans tag)
  have place := Option.some.inj (call.directory.symm.trans directory)
  obtain ⟨h,rd,_⟩ := Option.map_eq_some_iff.mp directory
  obtain ⟨v,found,owner⟩ := Option.map_eq_some_iff.mp gone.ret.end_.level
  obtain ⟨r,hit,row⟩ := (ok.packed_.at_ _ _ rd).low
  obtain ⟨q,link,level⟩ := (ok.packed_.at_ _ _ found).low
  have left : r 3=h 3 := row 3
  have child : q 2=.ptr leaf := (level 2).trans owner
  have pos := call.child.trans gone.prior
  let u := (t.put 6 (h 3)).put 7 (.ptr leaf)
  have ev : inspectEdge.exec t=some u := by
    simp [inspectEdge,ops,Script.exec,Atom.exec,Store.put,u,call.node,pos,
      ok.lookup hit,ok.lookup link,left,child]
  let chosen := if h 3=.ptr leaf then false else true
  have test_ : isLeft.target u=some (!chosen) := by
    by_cases eq : h 3=.ptr leaf <;> simp [isLeft,Comparison.target,u,Store.put,chosen,eq]
  have match_ : FingerTree.Code.read K a (if chosen then 4 else 3)=some (.ptr leaf) := by
    unfold chosen
    split
    · rename_i eq;exact Option.map_eq_some_iff.mpr ⟨_,rd,eq⟩
    · rename_i ne
      cases side
      · exact (ne (by simpa [FingerTree.Code.read,rd] using edge)).elim
      · exact edge
  have packet : ForkPath.Packet d K [] (t.reg 1) := call.list.symm ▸ gone.packet
  refine ⟨u,chosen,(inspectEdge.sound 0 ev).1,rfl,test_,
    ⟨call.parent,call.node,pos,gone.ret.end_.level,match_,⟨_,_,_,_,handle,place,tag,directory,back,ptr,coord⟩,
      at_.payload,packet,gone.detached,up,down⟩,?_⟩
  intro r ne6 ne7
  simp [u,Store.put,Function.update_of_ne ne6,Function.update_of_ne ne7]

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
