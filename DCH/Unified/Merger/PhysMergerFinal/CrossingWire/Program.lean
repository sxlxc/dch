module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Layout

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Mem bit)
open GuardWindowBridge.Schedule
open FingerTree24Mut (Step)

/-- Registers 0 and 8 hold the cursor and nil. Registers 1 and 2 hold the
box head and tail. Registers 3 through 6 hold the two site heads and tails. -/
abbrev WireStore := Store 24 10
abbrev WireStep := Step 24 10

def siteHeadReg (side : Bool) : Fin 24 := if side then 5 else 3
def siteTailReg (side : Bool) : Fin 24 := if side then 6 else 4

def readEdges : WireStep := .seqList [
  .read 0 2 7,.read 7 1 9,.read 7 2 10,.read 7 3 11,.read 7 4 12,
  .read 9 6 13,.read 10 6 14,.read 11 6 15,.read 12 6 16,
  .read 13 5 17,.read 0 8 18]

def putLines : WireStep := .seqList [
  .alloc 19,.write 19 0 9,.write 19 1 10,.alloc 20,.write 20 0 11,.write 20 1 12]

def putBounds (east : Bool) : WireStep := .seqList [
  .const 0 21,
  .alloc 22,.write 22 0 21,.write 22 1 (if east then 11 else 9),
  .write 22 2 (if east then 19 else 20),.write 22 4 (if east then 15 else 13),
  .alloc 23,.write 23 0 21,.write 23 1 (if east then 10 else 12),
  .write 23 2 (if east then 20 else 19),.write 23 4 (if east then 14 else 16),
  .read (if east then 15 else 13) 4 17]

def appendLink (head tail item : Fin 24) (field : Fin 10) : WireStep :=
  .seq (.ifEq tail 8 (.copy item head) (.write tail field item)) (.copy item tail)

def putSite (side : Bool) : WireStep := .seqList [
  .const (if side then 3 else 2) 18,.alloc 19,
  .write 19 0 (siteTailReg side),.write 19 2 22,.write 19 3 23,.write 19 6 18]

def finish (side : Bool) : WireStep := .seqList [
  appendLink (siteHeadReg side) (siteTailReg side) 19 1,
  .write 7 5 19,appendLink 1 2 7 6,.read 0 3 0]

def allocateSite : WireStep :=
  .seq putLines (.seq (.ifEq 17 18 (putBounds false) (putBounds true))
    (.ifEq 17 21 (putSite false) (putSite true)))

def wireStep : WireStep :=
  .seq readEdges (.seq allocateSite (.ifEq 17 21 (finish false) (finish true)))

def wireCrossingsRoutine : Routine 24 10 :=
  repeatWhileNeq 0 8 8 (wireStep.toRoutine 8)

theorem wireStep_cost : wireStep.cost = 86 := by decide

/-- Caller loads the event head in register 0 and initializes the other registers. -/
def wireArgs (head : Word) (h : Heap) : WireStore :=
  ⟨Function.update (fun _ => .nil) 0 head,h⟩

theorem fresh_insert (h : Heap) (r : Row) :
    (h.insert (h.keys.sup Nat.succ) r).keys.sup Nat.succ = h.keys.sup Nat.succ + 1 := by
  rw [keys_insert_eq,Finset.sup_insert]
  exact max_eq_left (Nat.le_succ _)

/-- Reading a cache follows its locator link in field 6. -/
def Cached (h : Heap) (v : Loc) :=
  ∃ r, h.lookup v.cache = some r ∧ r 6 = .ptr v.addr

structure Edges.Ready (q : Edges) (h : Heap) (e : Event) : Prop where
  ca : Cached h q.a
  cb : Cached h q.b
  cc : Cached h q.c
  cd : Cached h q.d
  node : ∃ r, h.lookup q.a.addr = some r ∧ r 5 = .ptr q.a.node
  side : ∃ r, h.lookup q.source.addr = some r ∧ r 4 = bit q.source.side
  src : e.row 8 = .ptr q.source.node
  dst : e.row 9 = .ptr q.target.node
  distinct : q.east = true → q.a.node ≠ q.c.node

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
