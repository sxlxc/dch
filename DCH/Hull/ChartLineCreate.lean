module

public import DCH.Hull.ChartLineLink
import Mathlib.Tactic

/-! On a new ticket, write the origin pointer and fetch the descriptor. This includes allocation of all five rows. -/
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


def finish : Text := ops [.write 14 4 0,.read 0 4 3]
def create : Code := .seq 0 (allocate.bank 1) (finish.code 0)

theorem create_runs (s : Mem) (old : Registry.Native.At c.registry c.extra s.heap db)
    (closed : Registry.Native.Closed c.registry db) (unused : ¬c.line i)
    (ptr : s.reg 14=.ptr a) (rd : s.heap.lookup a=some v)
    (away : a∉storage c.registry)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃t b,create.Runs s t 58 (s.size+5) ∧ Change c b s.heap t.heap db a i p ∧
      t.reg 3=.ptr (b.registry.nodes.address (.line i)) ∧ t.reg 14=s.reg 14 := by
  obtain ⟨u,d,run,data,handle⟩ :=
    allocate_runs (c:=c) (s.base (R:=14) (K:=1)) old closed unused
  have bank := allocate.bank_runs (s.extra (R:=14) (K:=1)) run
  rw [Store.extend_base] at bank
  let l : Mem := u.extend (s.extra (R:=14) (K:=1))
  have add : New c s.heap l.heap d db i p := by unfold New;rw [←x,←y];exact data
  have here : l.reg 0=.ptr (fresh s.heap) := handle
  have ticket : l.reg 14=.ptr a := ptr
  have live : a∈s.heap.keys := Finmap.mem_of_lookup_eq_some rd
  have ne : fresh s.heap≠a := fun eq => fresh_free _ (eq.symm ▸ live)
  have found := (add.same live).trans rd
  let w := Word.ptr (d.nodes.address (.line i))
  let t : Mem := ⟨Function.update l.reg 3 w,linked s.heap l.heap a v⟩
  have ev : finish.exec l=some t := by
    simp [finish,ops,Script.exec,Atom.exec,here,ticket,found,Finmap.lookup_insert_of_ne _ ne,
      add.back,Store.put,t,linked,w]
  have cap : l.size≤s.size+5 := run.output_size
  exact ⟨t,attach c d i,(Routine.seq_runs 0 bank (finish.sound 0 ev).1).mono le_rfl
    (max_le le_rfl cap),add.link old unused rd away,rfl,rfl⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
