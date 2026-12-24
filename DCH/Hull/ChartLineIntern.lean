module

public import DCH.Hull.ChartLineTicket
import Mathlib.Tactic

/-! Register the point chosen by TicketBook.intern, with the returned incidence pointer and exponent in the same final state. -/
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

structure Stored (c : Config) (h : Rows 6) (db : Links) (B : TicketBook) : Prop where
  registry : Registry.Native.At c.registry c.extra h db
  closed : Registry.Native.Closed c.registry db
  bound : ∀i,c.line i → i<B.next

theorem Stored.move (rep : Stored c h db B) (add : Change c b h k db a ((B.intern p).ret.tag p) p) :
    Stored b k db (B.intern p).ret := by
  refine ⟨add.at_,add.closed,?_⟩
  intro j hj
  change Ref.line j∈b.registry.nodes.live at hj
  rw [add.live] at hj
  rcases Finset.mem_insert.mp hj with equal|prior
  · cases equal
    exact ((B.intern p).ret.named (B.intern_ok p).2.1).1
  · exact (rep.bound j prior).trans_le (B.intern_ok p).1.grows

theorem intern_runs (s : Panel) (rep : Stored c s.heap db B)
    (ptr : s.reg 14=.ptr a) (rd : s.heap.lookup a=some v) (away : a∉storage c.registry)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2)
    (num : Number (s.reg 15) B.next) (id_ : v 3=power ((B.intern p).ret.tag p))
    (connected : p∈B.domain → Connection c s.heap a (B.tag p) p) :
    let T := (B.intern p).ret
    ∃t b,enroll.Runs s t 71 (s.size+5) ∧ Change c b s.heap t.heap db a (T.tag p) p ∧
      Stored b t.heap db T ∧ t.reg 3=.ptr (b.registry.nodes.address (.line (T.tag p))) ∧
      t.reg 14=s.reg 14 ∧ t.reg 15=power T.next ∧ t.reg 16=power (T.tag p) := by
  obtain ⟨fresh,count,_⟩ := lookup B p
  have unused : B.next=(B.intern p).ret.tag p → ¬c.line ((B.intern p).ret.tag p) :=
    fun e hit => (rep.bound _ hit).ne e.symm
  have prior : B.next≠(B.intern p).ret.tag p → Connection c s.heap a ((B.intern p).ret.tag p) p := by
    intro ne
    have has := not_not.mp (mt fresh.mpr ne)
    rw [(B.intern_ok p).1.tag p has]
    exact connected has
  obtain ⟨t,b,go,out,handle,ticket,pow,ex⟩ :=
    enroll_runs (p:=p) (c:=c) s rep.registry rep.closed ptr rd away x y num id_ unused prior
  rw [count] at pow
  exact ⟨t,b,go,out,rep.move out,handle,ticket,pow,ex⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
