module

public import DCH.Parametric.ResidentFleet
import Mathlib.Tactic

/-! Redistribution commands are linked native records. A command may
revisit any resident, and its semantic input is the preceding command's output. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.ResidentCommands
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open Incremental.ResidentBase (Image legal edited editCost)
open ResidentFleet
open scoped Classical

structure Command where
  addr : ℕ
  resident : ℕ
  point : Point
  erase : Bool

abbrev Summary := ℕ→Finset Point × ℕ
def summary (m : ℕ→Slot) : Summary := fun i => ((m i).image.points,(m i).history)
def advance (s : Summary) (c : Command) : Summary :=
  Function.update s c.resident (edited c.erase c.point (s c.resident).1,SecondaryHeader.nextHistory c.erase (s c.resident).2 (edited c.erase c.point (s c.resident).1).card)

theorem summary_changed (m : ℕ→Slot) (c : Command) (w : Image)
    (correct : w.points=edited c.erase c.point (m c.resident).image.points) :
    summary (changed m c.resident w c.erase)=advance (summary m) c := by
  funext i;by_cases eq : i=c.resident <;> simp [summary,changed,advance,eq,correct]

def front : List Command→Word
  | [] => .nil
  | c::_ => .ptr c.addr

def tag (erase : Bool) := if erase then Word.nil else .scalar 0
def row (c : Command) (next : Word) : Fin 6→Word := ![.ptr c.resident,.scalar c.point.1,.scalar c.point.2,tag c.erase,next,.nil]
def ListAt (h : Rows 6) : List Command→Prop
  | [] => True
  | c::cs => h.lookup c.addr=some (row c (front cs)) ∧ ListAt h cs

def External (A : Finset ℕ) (cs : List Command) := ∀c∈cs,c.addr∉A

theorem ListAt.move {h k A B cs} (read : ListAt h cs) (apart : External A cs) (frame : ResidentFleet.Frame h k A B) :
    ListAt k cs ∧ External B cs := by
  induction cs with
  | nil => exact ⟨trivial,by simp [External]⟩
  | cons c cs ih =>
    obtain ⟨live,rest⟩ := read
    have out := apart c List.mem_cons_self
    have mem := Finmap.mem_of_lookup_eq_some live
    obtain ⟨reads,free⟩ := ih rest (fun j hj => apart j (.tail _ hj))
    refine ⟨⟨(frame.rows _ mem out).trans live,reads⟩,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|later
    · exact frame.free mem out
    · exact free i later

def Valid (D : Finset ℕ) : Summary→List Command→Prop
  | _,[] => True
  | s,c::cs => c.resident∈D ∧ legal c.erase c.point (s c.resident).1 ∧ Valid D (advance s c) cs

def result : Summary→List Command→Summary
  | s,[] => s
  | s,c::cs => result (advance s c) cs

def work : Summary→List Command→ℕ
  | _,[] => 1
  | s,c::cs => SecondaryHeader.epochPrice c.erase (s c.resident).1.card+48+work (advance s c) cs

def capacity (D : Finset ℕ) (s : Summary) := ∑i∈D,(2+7*(s i).1.card)
def peak (D : Finset ℕ) : Summary→List Command→ℕ
  | s,[] => capacity D s
  | s,c::cs => max (capacity D s+7+6*(s c.resident).1.card) (peak D (advance s c) cs)

theorem fleet_space {h D m} (old : Rep h D m) :
    h.keys.card≤(h.keys\region D m).card+capacity D (summary m) := by
  have bound := Finset.card_biUnion_le (s:=D) (t:=fun i => (m i).region i)
  have sizes : ∀i∈D,((m i).region i).card≤2+7*(m i).image.points.card := by
    intro i hi
    have a := (old.slots _ hi).size
    have b := Finset.card_insert_le i (SecondaryHeader.names (m i).image (m i).header)
    change (insert i (SecondaryHeader.names (m i).image (m i).header)).card≤_
    omega
  have cap : (region D m).card≤capacity D (summary m) := bound.trans (Finset.sum_le_sum sizes)
  have subset : region D m⊆h.keys := by
    intro i hi
    obtain ⟨j,hj,hmem⟩ := Finset.mem_biUnion.mp hi
    exact slot_live (old.slots j hj) hmem
  have := Finset.card_sdiff_add_card_eq_card subset
  omega

abbrev Mem := Store 43 6
abbrev Code := Script 43 6
def mark : Code := .branch (.equal 39 42) (set 41 1) (assign (.clear 41))
def marker (w : Word) := if w=.nil then Word.scalar 1 else .nil
def marked (s : Mem) := s.put 41 (marker (s.reg 39))
theorem mark_exec (s : Mem) (zero : s.reg 42=.nil) : mark.exec s=some (marked s) := by
  by_cases eq : s.reg 39=.nil <;> simp [mark,marked,marker,eq,zero,Script.exec,Comparison.target,Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval]

def fetch : Code := ops [.read 39 0 0,.read 39 1 1,.read 39 2 2,.read 39 3 40,.read 39 4 39]
def loaded (s : Mem) (c : Command) (cs : List Command) :=
  ((((s.put 0 (.ptr c.resident)).put 1 (.scalar c.point.1)).put 2 (.scalar c.point.2)).put 40 (tag c.erase)).put 39 (front cs)
theorem fetch_exec {s : Mem} {c cs} (ptr : s.reg 39=front (c::cs)) (rd : ListAt s.heap (c::cs)) :
    fetch.exec s=some (loaded s c cs) := by
  simp [fetch,loaded,ops,Script.exec,Atom.exec,Store.put,ptr,front,rd.1,row]

def choose : Routine 43 6 := .branch (.equal 40 42) ((SecondaryHeader.epochEdit true).bank 4) ((SecondaryHeader.epochEdit false).bank 4)
def body := Routine.seq 42 (fetch.code 42) (.seq 42 choose (mark.code 42))
def test := Comparison.equal (41 : Fin 43) 42
def loop := Routine.repeatWhile test 42 body
def init : Code := .seq (assign (.clear 42)) mark
def program := Routine.seq 42 (init.code 42) loop

def Ready (s : Mem) (cs : List Command) :=
  s.reg 39=front cs ∧ s.reg 42=.nil ∧ s.reg 41=marker (front cs)

def navigation (row : Fin 6→Word) := (row 3,row 5)

def sidecars (h k : Rows 6) (D : Finset ℕ) (m : ℕ→Slot) :=
  ∀j∈D,(k.lookup (m j).header).map navigation=(h.lookup (m j).header).map navigation

end DCH.Parametric.ResidentCommands
