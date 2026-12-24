module

public import DCH.Hull.ChartSlotSoloRestoreRoot
public import DCH.Machine.Call
import Mathlib.Tactic

/-! The same execution preserves all persistent caller registers and the original detached occurrence. Determinism identifies the register states at the two intermediate returns. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {b s : Descent.Machine} {W : Rows 9} {m frame : Rows 6} {mate : ℕ → ℕ}

theorem endpoint {R F n k p q : ℕ} {code : Routine R F} {s t u : Store R F}
    (a : code.Runs s t n k) (b : code.Runs s u p q) : t=u := by
  obtain ⟨_,first,c,_⟩ := a.call
  obtain ⟨_,last,d,_⟩ := b.call
  exact first.symm.trans ((congrArg code.memory (c.unique d).1).trans last)

def Caller (s b : Descent.Machine) (slot : ℕ) :=
  b.reg 11=.ptr slot ∧ ∀i : Fin 37,i∈[5,8,10,12,13,14,33,34,35,36] → b.reg i=s.reg i

theorem Trace.caller (path : Trace fork x p side outside s b W)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (source : Wire.Solo H d A B l r p side) (single : (if side then T else S)={p})
    (hx : x∈fork.fork.upper) (pt : x.point=p)
    (ready : Descent.Ready s K mate m frame) (closed : Lift.Closed K)
    (arg : s.reg 0=.ptr (d.base p)) (header : s.reg 1=.ptr root) (slot : s.reg 2=.ptr x.addr) :
    Caller s b x.addr := by
  obtain ⟨_,_,t,_,u,_,_,_,_,_,_,_,_,_,_,_,_,_,_,stored,snd,_,_,_,replace_,_⟩ := path.records
  obtain ⟨t',_,_,_,a,_,run,_,_,_,result,launch,_⟩ :=
    replaceFirst_runs fork src lhs rhs source single outside hx pt ready closed arg header slot
  have same := endpoint replace_ run
  have vertical := (fork.solo source hx pt).1
  obtain ⟨row,rd,xx,yy⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload fork.parent.level.cells hx).2
  rw [fork.fork.upperHull.handles _ hx,pt] at rd
  rw [pt] at xx yy
  obtain ⟨a',_,_,issued,_,_,_,_,saved,held⟩ :=
    Descent.firstReturn_runs ready vertical ⟨row,rd,xx,yy⟩ arg header slot
  have mid := endpoint launch issued
  have fixed (i : Fin 37) (hi : i∈[5,8,10,11,12,13,14,33,34,35,36]) : b.reg i=a'.reg i := by
    have one := snd.output.saved i (.tail _ hi)
    have two := stored.ports.kept i (.tail _ (.tail _ (.tail _ hi)))
    rw [one,two,same,result.registers.saved i hi,mid]
  refine ⟨(fixed 11 (by decide)).trans saved,?_⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact (fixed _ (by decide)).trans (held _ (by decide))

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
