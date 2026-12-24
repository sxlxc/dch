module

public import DCH.Incremental.ResidentBase
import Mathlib.Tactic

/-! Native cursor control for deleting an input and rebuilding an upper
chain. Each surviving input row is reused and linked into the new list. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.ResidentBase
open PointerMachine Merger.Physical.BridgeCode
open InputRows (Mem Code Cell)
open scoped Classical

def emptyChart : Chart := ⟨[],∅,fun _ => ⟨none,(0,0),none⟩,.nil⟩

theorem empty_geometry : Rep (Columns.TreeMachine.contents emptyChart.read emptyChart.tree) ∅ := upperChain.empty_rep

@[simp] theorem empty_credit : emptyChart.credit ∅=0 := by
  simp [Chart.credit,emptyChart,TrackedChain.credit,AddPointMachine.potential,Kinetic.searchBank,Columns.TreeMachine.contents]

theorem empty_chart (s : Mem) (rt : s.reg 0=.nil) (hd : s.reg 26=.nil) (zero : s.reg 29=.nil) : ChartAt s emptyChart ∅ :=
  ⟨TrackedChain.Index.empty ..,empty_geometry,rt,hd,zero⟩

def marker (w : Word) := if w=.nil then Word.scalar 1 else .nil
def mark : Code := .branch (.equal 31 29) (set 35 1) (assign (.clear 35))

theorem mark_exec (s : Mem) (nil_ : s.reg 29=.nil) : mark.exec s=some (s.put 35 (marker (s.reg 31))) := by
  by_cases eq : s.reg 31=.nil <;> simp [mark,marker,Script.exec,Comparison.target,nil_,eq,Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval]

def beginScan : Code := .seq (ops [.assignment (.copy 30 31),.assignment (.clear 30),.assignment (.copy 1 33),
  .assignment (.copy 2 34),.assignment (.clear 0)]) mark

def started (s : Mem) := (((((s.put 31 (s.reg 30)).put 30 .nil).put 33 (s.reg 1)).put 34 (s.reg 2)).put 0 .nil).put 35 (marker (s.reg 30))

theorem begin_exec (s : Mem) (nil_ : s.reg 29=.nil) : beginScan.exec s=some (started s) := by
  let t := ((((s.put 31 (s.reg 30)).put 30 .nil).put 33 (s.reg 1)).put 34 (s.reg 2)).put 0 .nil
  have entry := mark_exec t (by simpa [t,Store.put] using nil_)
  simpa [beginScan,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,started] using entry

def readCell : Code := ops [.read 31 0 1,.read 31 1 2,.read 31 2 32]
def loaded (s : Mem) (a : Cell) (xs : List Cell) := ((s.put 1 (.scalar a.point.1)).put 2 (.scalar a.point.2)).put 32 (InputRows.front xs)

theorem read_exec {s : Mem} {a : Cell} {xs : List Cell} (ptr : s.reg 31=.ptr a.addr)
    (rd : s.heap.lookup a.addr=some (InputRows.row a.point (InputRows.front xs))) :
    readCell.exec s=some (loaded s a xs) := by
  simp [readCell,ops,Script.exec,Atom.exec,Store.put,InputRows.row,ptr,rd,loaded]

def relink : Code := ops [.write 31 2 30,.assignment (.copy 31 30)]

def linked (s : Mem) (a : Cell) (done_ : List Cell) : Mem :=
  ⟨Function.update s.reg 30 (.ptr a.addr),s.heap.insert a.addr (InputRows.row a.point (InputRows.front done_))⟩

theorem link_exec {s : Mem} {a : Cell} {xs done_ : List Cell} (ptr : s.reg 31=.ptr a.addr)
    (hd : s.reg 30=InputRows.front done_) (rd : s.heap.lookup a.addr=some (InputRows.row a.point (InputRows.front xs))) :
    relink.exec s=some (linked s a done_) := by
  simp [relink,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,hd,rd,InputRows.row_change,linked]

def advance : Code := .seq (assign (.copy 32 31)) mark

def advanced (s : Mem) := (s.put 31 (s.reg 32)).put 35 (marker (s.reg 32))

theorem advance_exec (s : Mem) (nil_ : s.reg 29=.nil) : advance.exec s=some (advanced s) := by
  have set_ := mark_exec (s.put 31 (s.reg 32)) (by simpa [Store.put] using nil_)
  simpa [advance,assign,Script.exec,Atom.exec,Assignment.eval,Store.put,advanced] using set_

def retain : Routine 37 6 := .seq 29 (relink.code 29) insertChart
def discard := Arena.freePtr (R:=33) (F:=4) 31

def choose : Routine 37 6 := .branch (.equal 1 33) (.branch (.equal 2 34) discard retain) retain
def body : Routine 37 6 := .seq 29 (readCell.code 29) (.seq 29 choose (advance.code 29))
def test := Comparison.equal (35 : Fin 37) 29
def scan := Routine.repeatWhile test 29 body
def prepare := Routine.seq 29 ((Arena.sweep 26 4).bank 7) (beginScan.code 29)
def rebuild := Routine.seq 29 prepare scan

structure ScanAt (s : Mem) (pending done_ : List Cell) (c : Chart) (p : Point) : Prop where
  base : BaseAt s done_ c
  pendingList : InputRows.ListRep s.heap pending
  apart : Disjoint (InputRows.names pending) (footprint done_ c)
  fresh : Disjoint (InputRows.points pending) (InputRows.points done_)
  cursor : s.reg 31=InputRows.front pending
  flag : s.reg 35=marker (InputRows.front pending)
  x : s.reg 33=.scalar p.1
  y : s.reg 34=.scalar p.2
  bound : c.rows.length≤6*done_.length

def occupied (xs done_ : List Cell) (c : Chart) := InputRows.names xs∪footprint done_ c

theorem ScanAt.live {s xs done_ c p} (state : ScanAt s xs done_ c p) : occupied xs done_ c⊆s.heap.keys :=
  Finset.union_subset state.pendingList.cells.live state.base.live

end DCH.Incremental.ResidentBase
