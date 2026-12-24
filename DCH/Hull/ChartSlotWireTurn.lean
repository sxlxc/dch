module

public import DCH.Hull.ChartSlotWireBind
import Mathlib.Tactic

/-! Branch on the merger locator and advance the child thread belonging to that side. A successful comparison of point bases identifies the actual child occurrence. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

theorem tailPath (src : Path H (X++Y)) : Path H Y := by
  induction X with
  | nil => exact src
  | cons _ _ ih => exact ih (Merger.Physical.Chain.tail src)

theorem equal_point (src : Path H (x::X)) (dest : Path H (y::Y))
    (eq : x.base=y.base) : x.point=y.point := by
  obtain ⟨_,_,_,_,⟨a,rd,a₁,a₂⟩,_⟩ := src
  obtain ⟨_,_,_,_,⟨b,hit,b₁,b₂⟩,_⟩ := dest
  rw [eq] at rd
  cases Option.some.inj (rd.symm.trans hit)
  exact Prod.ext (Word.scalar.inj (a₁.symm.trans b₁)) (Word.scalar.inj (a₂.symm.trans b₂))

structure Bound (s t : Machine) (side : Bool) (v x : Vertex) (Y R : List Vertex) : Prop where
  heap : t.heap=marked s.heap v.addr (s.reg 9) (.ptr x.addr)
  hold : Fixed s t
  next : Begun t Y
  src : t.reg (cursorReg side)=cursor R
  peer : t.reg (cursorReg (!side))=s.reg (cursorReg (!side))

theorem bind_runs (s : Machine) (side : Bool) (y : Vertex)
    (on_ : Begun s (y::Y)) (hit : s.reg (cursorReg side)=cursor X)
    (src : Path s.heap X) (dest : Path s.heap (y::Y))
    (mem : y.base∈X.map Merger.Physical.Cell.base) :
    ∃t pre x rest, X=pre++x::rest ∧ x.point=y.point ∧
      (bind side).Runs s t (9*pre.length+22) s.size ∧ Bound s t side y x Y rest := by
  cases X with
  | nil => cases mem
  | cons z zs =>
    obtain ⟨u,start,heap,kept,a⟩ := ready_runs s side y z on_.1 hit src dest on_.2.1
    obtain ⟨v,pre,x,rest,take_,same,run,heap',other,b⟩ :=
      spin_runs u side y (heap.symm ▸ src) a mem
    have e := heap'.trans heap
    rw [take_] at src
    have path : Path v.heap (x::rest) := e.symm ▸ tailPath src
    have dest' : Path v.heap (y::Y) := e.symm ▸ dest
    have old (i : Fin 16) (h : i≠cursorReg side) (a : i≠4) (b : i≠6) (c : i≠7) :
        v.reg i=s.reg i := (other i h b c).trans (kept i a b c)
    have arg : v.reg 0=.ptr y.addr :=
      (old 0 (by cases side <;> decide) (by decide) (by decide) (by decide)).trans on_.1
    obtain ⟨t,last,edit,fixed,begun,next,peer⟩ := step_runs v side arg b path dest'
    have full := Routine.seq_runs 0 start (Routine.seq_runs 0 run last)
    have size : u.size=s.size := congrArg (fun h : Rows 9 => h.keys.card) heap
    have size' : v.size=s.size := congrArg (fun h : Rows 9 => h.keys.card) e
    refine ⟨t,pre,x,rest,take_,equal_point path dest' same,full.mono (by omega) (by omega),
      ⟨by rw [edit,e,old 9 (by cases side <;> decide) (by decide) (by decide) (by decide)],?_,begun,next,peer.trans ?_⟩⟩
    · intro i hi
      have ne (j : Fin 16) (lt : j.val<9) : i≠j := fun eq => Nat.not_lt_of_ge hi (eq.symm ▸ lt)
      exact (fixed i hi).trans (old i (ne _ (by cases side <;> decide)) (ne _ (by decide))
        (ne _ (by decide)) (ne _ (by decide)))
    · exact old _ (by cases side <;> decide) (by cases side <;> decide)
        (by cases side <;> decide) (by cases side <;> decide)

def sideTag (H : Rows 9) (y : Vertex) (side : Bool) :=
  ∃i tag,word H y.addr 3=some (.ptr i) ∧ word H i 3=some tag ∧ (tag=.nil ↔ side=true)

def selectSide : Fragment := ops [.read 0 3 5,.read 5 3 5]
def testSide : Comparison 16 := .equal 5 2
def turn : Program := .seq 0 (selectSide.code 0) (.branch testSide (bind true) (bind false))

theorem turn_runs (s : Machine) (side : Bool) (y : Vertex)
    (tagged : sideTag s.heap y side)
    (on_ : Begun s (y::Y)) (hit : s.reg (cursorReg side)=cursor X)
    (src : Path s.heap X) (dest : Path s.heap (y::Y))
    (mem : y.base∈X.map Merger.Physical.Cell.base) :
    ∃t pre x rest, X=pre++x::rest ∧ x.point=y.point ∧
      turn.Runs s t (9*pre.length+28) s.size ∧ Bound s t side y x Y rest := by
  obtain ⟨i,tag,first,last,same⟩ := tagged
  obtain ⟨v,hit₁,f₁⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨w,hit₂,f₂⟩ := Option.map_eq_some_iff.mp last
  let u := s.put 5 tag
  have ev : selectSide.exec s=some u := by
    simp [selectSide,ops,Script.exec,Atom.exec,show s.reg 0=.ptr y.addr from on_.1,
      hit₁,f₁,hit₂,f₂,u,Store.put]
  have guard_ : testSide.target u=some side := by
    simp [testSide,Comparison.target,u,Store.put,on_.2.1,same]
  have reg : u.reg (cursorReg side)=cursor X := by cases side <;> exact hit
  obtain ⟨t,pre,x,rest,take_,eq,run,more⟩ := bind_runs u side y ⟨on_.1,on_.2.1,on_.2.2⟩ reg src dest mem
  have branch := Routine.branch_runs (P:=bind true) (Q:=bind false) guard_
    (t:=t) (k:=9*pre.length+22) (peak:=u.size) (by cases side <;> exact run)
  have full := Routine.seq_runs 0 (selectSide.sound 0 ev).1 branch
  have cost : Script.cost selectSide=4 := rfl
  refine ⟨t,pre,x,rest,take_,eq,full.mono (by omega) (max_le le_rfl (max_le le_rfl le_rfl)),
    more.heap,?_,more.next,more.src,more.peer.trans ?_⟩
  · intro i hi;rw [more.hold _ hi]
    exact Function.update_of_ne (show i≠5 from by omega) ..
  · cases side <;> rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
