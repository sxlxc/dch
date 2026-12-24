module

public import DCH.Hull.ChartSlotGroveDeferredReturn
import Mathlib.Tactic

/-! Liveness for postponed erasures. The card attached to the base must be the current incarnation recorded in the corresponding owner. -/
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

/-- Descriptors and owner cells are outside the mutable primary arena. -/
def Flag (d : JoinDelete.Physical.Directory) (H : Rows 9) (mate : ℕ → ℕ)
    (m frame : Rows 6) (L : Finset Point) (p : Point) :=
  ∃base card a link b owner c,m.lookup (d.base p)=some base ∧ base 5=.ptr card ∧
    m.lookup card=some a ∧ Outside H mate card ∧ a 3=.ptr link ∧
    frame.lookup link=some b ∧ b 3=.ptr owner ∧ frame.lookup owner=some c ∧
    (c 2=.ptr card ↔ p∈L)

def Flags (d : JoinDelete.Physical.Directory) (H : Rows 9) (mate : ℕ → ℕ)
    (m frame : Rows 6) (L S : Finset Point) :=
  ∀p∈S,Flag d H mate m frame L p

theorem Flags.keep (flags : Flags d H mate m frame L S)
    (held : Kept H m mate J k next) (sub : T⊆S) : Flags d J next k frame L T := by
  intro p hp
  obtain ⟨b,i,a,j,f,o,c,rd,ptr,hit,off,link,desc,back,who,here⟩ := flags p (sub hp)
  obtain ⟨u,base,eq⟩ := held.link _ _ rd
  obtain ⟨card,away⟩ := held.spare _ (Finmap.mem_of_lookup_eq_some hit) off
  exact ⟨_,i,_,j,_,o,_,base,eq.trans ptr,card.trans hit,away,link,desc,back,who,here⟩

def test : Comparison 37 := .equal 6 7
def fresh : Comparison 37 := .equal 2 1
def guard_ : Fragment := .seq (assign (.clear 6))
  (.branch (.equal 0 34) (assign (.constant 1 7)) (assign (.clear 7)))

def mark : Fragment := ops [.read 0 0 1,.read 1 5 1,.read 1 3 2,.read 2 3 2,.read 2 2 2]
def advance : Fragment := .seq (ops [.read 0 1 0]) guard_
def beginCall : Fragment := ops [.read 0 1 33,.assignment (.copy 0 36),
  .assignment (.copy 0 2),.read 0 0 0]
def resume : Fragment := .seq
  (.branch (.equal 0 1) (assign (.copy 33 0)) (assign (.copy 0 0)))
  (.seq (.branch (.equal 35 36) (assign (.copy 0 35)) (assign (.copy 35 35))) guard_)
def prune : Descent.Program := .seq 0 (beginCall.code 0) (.seq 0 roundPacket (resume.code 0))
def body : Descent.Program := .seq 0 (mark.code 0) (.branch fresh (advance.code 0) prune)
def loop : Descent.Program := .repeatWhile test 0 body

def Guard (s : Machine) := test.target s=some (decide (s.reg 0≠s.reg 34))

def guarded (s : Machine) := (s.put 6 .nil).put 7
  (if s.reg 0=s.reg 34 then .scalar 1 else .nil)

theorem guarded_exec (s : Machine) : guard_.exec s=some (guarded s) ∧ Guard (guarded s) := by
  by_cases eq : s.reg 0=s.reg 34 <;>
    simp [guard_,guarded,Script.exec,Atom.exec,assign,Assignment.eval,Store.put,
      Guard,test,Comparison.target,eq]

theorem frame_read (ok : Descent.Ready s H mate m frame) {a} {r : Slot.Row}
    (hit : frame.lookup a=some r) : s.heap.lookup a=some r := by
  rw [ok.heap,Finmap.lookup_union_right (fun h => ok.dis _ h (Finmap.mem_of_lookup_eq_some hit)),hit]

def Same (s t : Machine) := t.heap=s.heap ∧
  ∀i : Fin 37, i=0 ∨ 2 < i.val → t.reg i=s.reg i

theorem mark_runs (ok : Descent.Ready s H mate m frame)
    (top : At d H S node (A++x::B)) (pos : s.reg 0=.ptr x.addr)
    (alive : Flag d H mate m frame L x.point) :
    ∃t,(mark.code 0).Runs s t 10 s.size ∧ Same s t ∧
      fresh.target t=some (decide (x.point∈L)) ∧ Descent.Ready t H mate m frame := by
  have hx : x∈A++x::B := by simp
  have shell := Merger.Physical.SourceSplice.Chain.hasPayload top.thread.cells hx
  obtain ⟨v,found,eq⟩ := Option.map_eq_some_iff.mp shell.1
  obtain ⟨r,hit,lo⟩ := (ok.packed_.at_ _ _ found).low
  obtain ⟨b,i,a,j,f,o,c,rd,ptr,memo,_,link,desc,back,who,here⟩ := alive
  have base : r 0=.ptr (d.base x.point) := (lo 0).trans (eq.trans
    (congrArg Word.ptr (top.hull.handles x hx)))
  let t := (s.put 1 (.ptr i)).put 2 (c 2)
  have ev : mark.exec s=some t := by
    simp [mark,ops,Script.exec,Atom.exec,Store.put,pos,ok.lookup hit,base,ok.lookup rd,ptr,
      ok.lookup memo,link,frame_read ok desc,back,frame_read ok who,t]
  refine ⟨t,(mark.sound 0 ev).1,⟨rfl,?_⟩,?_,⟨ok.heap,ok.dis,ok.packed_,ok.release⟩⟩
  · intro z hz
    have a : z≠1 := by rcases hz with rfl|h <;> omega
    have b : z≠2 := by rcases hz with rfl|h <;> omega
    simp [t,Store.put,a,b]
  · simp [fresh,Comparison.target,t,Store.put,here]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
