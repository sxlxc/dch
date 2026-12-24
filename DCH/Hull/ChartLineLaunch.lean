module

public import DCH.Hull.ChartLineIntern
import Mathlib.Tactic

/-! The line registration bank fits below the saved primary handles. Ticket and counter survive for subsequent calls. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Lines
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open IntervalTree.Registry.Native (Lane loc moreExtra fresh fresh_free register addKey)
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {c b : Config} {h k m frame : Rows 6} {i r a : ℕ} {db : Links}
  {p : Point} {v : Record} {s t : Mem} {d : Book}

open Outer.Catalog (TicketBook)
variable {B : TicketBook}

abbrev Bench := PointerMachine.Store (37+2) 6
abbrev Code39 := Routine (37+2) 6
abbrev Script39 := Script (37+2) 6

def launch : Script39 := ops [.assignment (.copy 0 26),
  .assignment (.copy 1 27),
  .assignment (.copy 5 28),
  .assignment (.copy 10 29),
  .assignment (.copy 12 30),
  .assignment (.copy 13 31),
  .assignment (.copy 14 34),
  .assignment (.copy 1 2),
  .assignment (.copy 0 1),
  .assignment (.copy 38 14),
  .assignment (.copy 37 15)]
def recover : Script39 := ops [.assignment (.copy 3 33),
  .assignment (.copy 16 32),
  .assignment (.copy 15 37),
  .assignment (.copy 26 0),
  .assignment (.copy 27 1),
  .assignment (.copy 28 5),
  .assignment (.copy 29 10),
  .assignment (.copy 30 12),
  .assignment (.copy 31 13),
  .assignment (.copy 34 14)]

def launched (s : Bench) := (((((((((((s.put 26 (s.reg 0)).put 27 (s.reg 1)).put 28 (s.reg 5)).put 29 (s.reg 10)).put 30 (s.reg 12)).put 31 (s.reg 13)).put 34 (s.reg 14)).put 2 (s.reg 1)).put 1 (s.reg 0)).put 14 (s.reg 38)).put 15 (s.reg 37))
def recovered (s : Bench) := ((((((((((s.put 33 (s.reg 3)).put 32 (s.reg 16)).put 37 (s.reg 15)).put 0 (s.reg 26)).put 1 (s.reg 27)).put 5 (s.reg 28)).put 10 (s.reg 29)).put 12 (s.reg 30)).put 13 (s.reg 31)).put 14 (s.reg 34))

def openLine : Code39 := .seq 0 (launch.code 0) (.seq 0 (enroll.bank 22) (recover.code 0))

structure Saved (s t : Bench) : Prop where
  x : t.reg 0=s.reg 0
  y : t.reg 1=s.reg 1
  level : t.reg 5=s.reg 5
  rank : t.reg 10=s.reg 10
  lo : t.reg 12=s.reg 12
  hi : t.reg 13=s.reg 13
  chain : t.reg 14=s.reg 14
  tail : t.reg 25=s.reg 25
  top : t.reg 35=s.reg 35
  bot : t.reg 36=s.reg 36
  ticket : t.reg 38=s.reg 38

set_option maxRecDepth 4096 in
theorem openLine_runs (s : Bench) (rep : Stored c s.heap db B)
    (ptr : s.reg 38=.ptr a) (rd : s.heap.lookup a=some v) (away : a∉storage c.registry)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (num : Number (s.reg 37) B.next) (id_ : v 3=power ((B.intern p).ret.tag p))
    (connected : p∈B.domain → Connection c s.heap a (B.tag p) p) :
    let T := (B.intern p).ret
    ∃t b,openLine.Runs s t 115 (s.size+5) ∧ Change c b s.heap t.heap db a (T.tag p) p ∧
      Stored b t.heap db T ∧ Saved s t ∧ t.reg 33=.ptr (b.registry.nodes.address (.line (T.tag p))) ∧
      t.reg 37=power T.next ∧ t.reg 32=power (T.tag p) := by
  let u := launched s
  have ev : launch.exec s=some u := rfl
  obtain ⟨l,b,run,add,post,handle,_,more,val⟩ := intern_runs (p:=p) (c:=c)
    (u.base (R:=17) (K:=22)) rep ptr rd away x y num id_ connected
  let r : Bench := l.extend (u.extra (R:=17) (K:=22))
  have bank := enroll.bank_runs (u.extra (R:=17) (K:=22)) run
  rw [Store.extend_base] at bank
  have back : recover.exec r=some (recovered r) := rfl
  have full := Routine.seq_runs 0 (launch.sound 0 ev).1 (Routine.seq_runs 0 bank (recover.sound 0 back).1)
  have cap : r.size≤s.size+5 := run.output_size
  exact ⟨recovered r,b,full.mono le_rfl (max_le (Nat.le_add_right ..) (max_le le_rfl cap)),
    add,post,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,handle,more,val⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
