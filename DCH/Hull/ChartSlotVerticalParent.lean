module

public import DCH.Hull.ChartSlotVerticalReturn
import Mathlib.Tactic

/-! Return through the installed child backlink and read the parent's locator and merger directory directly from the stored occurrence and counted header. -/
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

variable {slot : ℕ}

theorem ReturnStack.caller (stack : ReturnStack H base node i (n+1) leaf last) :
    ∃a z,ReturnStack H base node i n a z ∧ Occurrence H base a z ∧ a∈H.keys ∧ Portal H a z leaf ∧
      FingerTree.Code.read H z 5=some (.ptr last) ∧ FingerTree.Code.read H last 4=some (.ptr z) := by
  induction n generalizing node i with
  | zero =>
    cases stack with
    | more at_ alive link portal ret tail =>
      cases tail
      exact ⟨_,_,.here at_,at_,alive,portal,link,ret⟩
  | succ n ih =>
    cases stack with
    | more at_ alive link portal ret tail =>
      obtain ⟨a,z,st,hz,l,tag,low,up⟩ := ih tail
      exact ⟨a,z,.more at_ alive link portal ret st,hz,l,tag,low,up⟩

def ascend : Fragment := ops [.read 2 4 3,.read 3 0 3,.read 3 2 4,
    .assignment (.copy 0 1),.read 3 3 0,.read 4 0 9]

structure Call (H : Rows 9) (s t : Machine) (a z : ℕ) : Prop where
  parent : t.reg 3=.ptr z
  node : t.reg 4=.ptr a
  child : t.reg 2=s.reg 2
  locator : FingerTree.Code.read H z 3=some (t.reg 0)
  directory : FingerTree.Code.read H a 0=some (t.reg 9)
  list : t.reg 1=s.reg 0
  preserved : ∀r : Fin 37, 5≤r.val → r≠9 → t.reg r=s.reg r

theorem ascend_runs (ok : Ready s H mate m frame)
    (stack : ReturnStack H base node i (n+1) leaf last) (at_ : s.reg 2=.ptr last) :
    ∃t a z,(ascend.code 0).Runs s t 12 s.size ∧ t.heap=s.heap ∧ Call H s t a z ∧
      ReturnStack H base node i n a z ∧ Occurrence H base a z ∧ Portal H a z leaf ∧
      FingerTree.Code.read H z 5=some (.ptr last) ∧ FingerTree.Code.read H last 4=some (.ptr z) := by
  obtain ⟨a,z,st,occ,alive,portal,down,up⟩ := stack.caller
  obtain ⟨x,hx,ptr⟩ := Option.map_eq_some_iff.mp up
  obtain ⟨y,hy,own⟩ := Option.map_eq_some_iff.mp occ.level
  obtain ⟨d,hd⟩ := Finmap.mem_iff.mp (show a∈H from alive)
  obtain ⟨row,rd,lo⟩ := (ok.packed_.at_ _ _ hx).low
  obtain ⟨tail,hit,hi⟩ := (ok.packed_.at_ _ _ hx).high
  obtain ⟨item,here,low⟩ := (ok.packed_.at_ _ _ hy).low
  obtain ⟨root,root_,level⟩ := (ok.packed_.at_ _ _ hd).low
  have mate_ : row 4=.ptr (mate last) := lo 4
  have next : tail 0=.ptr z := (hi 0).trans ptr
  have node_ : item 2=.ptr a := (low 2).trans own
  let t := (((((s.put 3 (.ptr (mate last))).put 3 (.ptr z)).put 4 (.ptr a)).put 1 (s.reg 0)).put 0
    (item 3)).put 9 (root 0)
  have ev : ascend.exec s=some t := by
    simp [ascend,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,at_,ok.lookup rd,
      mate_,ok.lookup hit,next,ok.lookup here,node_,ok.lookup root_]
  refine ⟨t,a,z,(ascend.sound 0 ev).1,rfl,⟨rfl,rfl,rfl,Option.map_eq_some_iff.mpr ⟨_,hy,(low 3).symm⟩,
    Option.map_eq_some_iff.mpr ⟨_,hd,(level 0).symm⟩,rfl,?_⟩,st,occ,portal,down,up⟩
  intro r ge ne9
  have ne (j : Fin 37) (lt : j.val<5) : r≠j := fun eq => Nat.not_lt_of_ge ge (eq.symm ▸ lt)
  simp [t,Store.put,Function.update_of_ne ne9,Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)),Function.update_of_ne (ne 3 (by decide)),
    Function.update_of_ne (ne 4 (by decide))]

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
