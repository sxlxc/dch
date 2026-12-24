module

public import DCH.Hull.ChartSlotPair
import Mathlib.Tactic

/-! The leaf header, public point base, and first hull occurrence
are distinct. Their forward and backward links and counts agree
with the physical Join--Delete layout, including the initial locator. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame
open JoinDelete.Physical
open Merger.Physical.BridgeCode (Script Atom assign)
open scoped Classical

def places : List Reg := [3,7,2,6,4,9]
def baseSource : Source := ![0,1,2,11,3,4,4,11,11]
def rootSource : Source := ![11,4,0,11,11,11,11,11,4]
def slotSource : Source := ![3,11,2,11,11,11,11,11,11]

def clear : Text := assign (.clear 11)
def count : Text := assign (.constant 1 0)
def leafBase : Program := .seq 0 (clear.code 0) (setPair 3 7 baseSource)
def leafTop : Program := .seq 0 (count.code 0)
  (.seq 0 (setPair 2 6 rootSource) (setPair 4 9 slotSource))
def fill : Program := .seq 0 leafBase leafTop
def singleton : Program := .seq 0 (reserve places) fill

abbrev Name := Reg → ℕ

structure Raw (m : Rows 6) (name : Name) (p : Point) : Prop where
  base : Pair m (name 3) (name 7) (Singleton.baseRecord p (name 2) (name 3) (name 4))
  root : Pair m (name 2) (name 6) (Singleton.rootRecord (name 4))
  occurrence : Pair m (name 4) (name 9) (Singleton.slotRecord (name 2) (name 3))

variable {m w k frame : Rows 6} {s t : Work} {name : Name}

theorem Reserved.diff (ok : Reserved s t m w places name) {i j : Reg}
    (hi : i∈places) (hj : j∈places) (ne : i≠j) : name i≠name j :=
  fun eq => ne (ok.unique hi hj eq)

theorem base_runs (p : Point) (ok : Reserved s t m w places name)
    (eq : t.heap=w ∪ frame) (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2) :
    ∃k,leafBase.Runs t ⟨(t.put 11 .nil).reg,k ∪ frame⟩ 23 t.size ∧
      Blocks.Rewrite w k [name 3,name 7] ∧
      Pair k (name 3) (name 7) (Singleton.baseRecord p (name 2) (name 3) (name 4)) := by
  let z := t.put 11 .nil
  have ev : clear.exec t=some z := rfl
  have values : z.reg ∘ baseSource=Singleton.baseRecord p (name 2) (name 3) (name 4) := by
    have a := (ok.held 0 (by decide) (by decide)).trans x
    have b := (ok.held 1 (by decide) (by decide)).trans y
    have c := ok.output 2 (by decide)
    have d := ok.output 3 (by decide)
    have e := ok.output 4 (by decide)
    funext f;fin_cases f <;> first | rfl | exact a | exact b | exact c | exact d | exact e
  obtain ⟨k,run,edit,data⟩ := pair_runs z 3 7 _ eq (ok.output 3 (by decide))
    (ok.output 7 (by decide)) (ok.live _ (by decide)) (ok.live _ (by decide))
    (ok.diff (by decide) (by decide) (by decide)) values
  exact ⟨k,(Routine.seq_runs 0 (clear.sound 0 ev).1 run).mono le_rfl
    (max_le le_rfl le_rfl),edit,data⟩

def finalRegs (t : Work) := ((t.put 11 .nil).put 0 (.scalar 1)).reg

theorem fill_runs (p : Point) (ok : Reserved s t m w places name)
    (eq : t.heap=w ∪ frame) (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2) :
    ∃k,fill.Runs t ⟨finalRegs t,k ∪ frame⟩ 69 t.size ∧
      Blocks.Rewrite w k (places.map name) ∧ Raw k name p := by
  obtain ⟨b,base_,edit,base⟩ := base_runs p ok eq x y
  let q : Work := ⟨(t.put 11 .nil).reg,b ∪ frame⟩
  let z := q.put 0 (.scalar 1)
  have ev : count.exec q=some z := rfl
  have root_ : z.reg ∘ rootSource=Singleton.rootRecord (name 4) := by
    have src := ok.output 4 (by decide)
    funext f;fin_cases f <;> first | rfl | exact src
  have slot_ : z.reg ∘ slotSource=Singleton.slotRecord (name 2) (name 3) := by
    have a := ok.output 2 (by decide)
    have b := ok.output 3 (by decide)
    funext f;fin_cases f <;> first | rfl | exact a | exact b
  obtain ⟨r,rootRun,head,root⟩ := pair_runs z 2 6 _ (m:=b) (frame:=frame) rfl
    (ok.output 2 (by decide)) (ok.output 6 (by decide))
    (live_after edit (ok.live _ (by decide))) (live_after edit (ok.live _ (by decide)))
    (ok.diff (by decide) (by decide) (by decide)) root_
  obtain ⟨k,slotRun,shell,slot⟩ := pair_runs (⟨z.reg,r ∪ frame⟩ : Work) 4 9 _
    (m:=r) (frame:=frame) rfl (ok.output 4 (by decide)) (ok.output 9 (by decide))
    (live_after head (live_after edit (ok.live _ (by decide))))
    (live_after head (live_after edit (ok.live _ (by decide))))
    (ok.diff (by decide) (by decide) (by decide)) slot_
  have go := Routine.seq_runs 0 base_ (Routine.seq_runs 0 (count.sound 0 ev).1
    (Routine.seq_runs 0 rootRun slotRun))
  have fit : q.size≤t.size := base_.output_size
  have cap : (⟨z.reg,r ∪ frame⟩ : Work).size≤t.size := rootRun.output_size.trans fit
  have dist (a b : Reg) (ha : a∈places) (hb : b∈places) (ne : a≠b) : name a≠name b :=
    ok.diff ha hb ne
  refine ⟨k,go.mono le_rfl (max_le le_rfl (max_le fit (max_le fit cap))),
    edit.trans (head.trans shell),base.unchanged (head.trans shell) ?_ ?_,
    root.unchanged shell ?_ ?_,slot⟩
  all_goals
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
    repeat' first | constructor | apply dist <;> decide

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
