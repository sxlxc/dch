module

public import DCH.Hull.ChartSlotGroveDeferredReport
import Mathlib.Tactic

/-! Start and finish the physical cleanup walk using the half-open interval left by the merger return. The old successor is never read after retirement. -/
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

open Merger.Physical.SourceSplice (firstWord ptr headAddr)
open Prepare.Operand.Index (same_cells)

def beginSweep : Fragment := .seq (ops [.assignment (.copy 0 35),.assignment (.copy 1 34)]) guard_
def started (s : Machine) := guarded ((s.put 35 (s.reg 0)).put 34 (s.reg 1))

theorem beginSweep_runs (win : Window d p S node (Upward.output s H))
    (zero : s.reg 8=.nil) (family : Family hs ranks ∅ d H l node X) (high : 1<l.weight)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (flags : Flags d H mate m frame L l.lines) :
    ∃A R B t,(beginSweep.code 0).Runs s t 12 s.size ∧ t.size=s.size ∧
      Safe s t ∧ X=A++R++B ∧ R.map Cell.point=packet S p ∧
      Scanning hs ranks d node frame L A [] R B l t H m mate := by
  obtain ⟨A,R,B,chain,raw,_,lo,hi⟩ := win.rows
  have cells := same_cells family.current.thread chain
  have layout : Family hs ranks ∅ d H l node ((A++[])++(R++B)) := by
    rw [List.append_nil,←List.append_assoc,←cells];exact family
  have st : s.reg 0=head (R++B) := by
    change s.reg 0=firstWord R (headAddr B) at lo
    rw [lo]
    cases R <;> cases B <;> rfl
  have end_ : s.reg 1=head B := by
    change s.reg 1=ptr (headAddr B) at hi
    rw [hi];cases B <;> rfl
  have start : (ops [.assignment (.copy 0 35),.assignment (.copy 1 34)]).exec s=
      some ((s.put 35 (s.reg 0)).put 34 (s.reg 1)) := rfl
  have ev : beginSweep.exec s=some (started s) := by
    rw [beginSweep,Script.exec,start];exact (guarded_exec _).1
  refine ⟨A,R,B,started s,(beginSweep.sound 0 ev).1.mono (by decide) le_rfl,rfl,?_,cells,raw,
    layout,high,⟨ok.heap,ok.dis,ok.packed_,ok.release⟩,closed,flags,by simp,
    (guarded_exec _).2,st,st,end_,win.header,zero⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl

def endSweep : Fragment := ops [.assignment (.copy 35 0),.assignment (.copy 34 1)]
def finished (s : Machine) := (s.put 0 (s.reg 35)).put 1 (s.reg 34)

theorem Scanning.endSweep_runs (st : Scanning hs ranks d node frame L A Y [] B l s H m mate)
    (shape : UpperChain l.lines=UpperChain (S.erase p))
    (raw : Y.map Cell.point=packet S p) :
    ∃t,(endSweep.code 0).Runs s t 4 s.size ∧ t.size=s.size ∧
      Safe s t ∧ Descent.Ready t H mate m frame ∧
      Window d p S node (Upward.output t H) ∧ t.reg 8=.nil := by
  have ev : endSweep.exec s=some (finished s) := rfl
  have ok : At d H l.lines node (A++Y++B) := st.family.current
  refine ⟨_,(endSweep.sound 0 ev).1,rfl,?_,⟨st.ok.heap,st.ok.dis,st.ok.packed_,st.ok.release⟩,
    ⟨st.root,A,Y,B,⟨ok.thread,ok.count⟩,⟨ok.hull.chain,ok.hull.points.trans shape,ok.hull.handles⟩,
      raw,?_,?_⟩,st.zero⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl
  · change s.reg 35=_
    rw [st.first]
    cases Y <;> cases B <;> rfl
  · change s.reg 34=_
    rw [st.last]
    cases B <;> rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
