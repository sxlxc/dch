module

public import DCH.Hull.ChartBucketEnrolRef
import Mathlib.Tactic

/-! Allocate a writable cell and register a line. The incidence descriptor points to the cell and the cell points back. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Lines
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open IntervalTree.Registry.Native (Lane loc moreExtra fresh fresh_free register addKey)
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

abbrev Book := IntervalTree.Registry.Native.Directory
abbrev Record := Fin 6 → Word
abbrev Links := IntervalTree.Registry.State
abbrev Mem := PointerMachine.Store (14+1) 6
abbrev Code := Routine (14+1) 6
abbrev Text := Script (14+1) 6

variable {c b : Config} {h k m frame : Rows 6} {i r a : ℕ} {db : Links}
  {p : Point} {v : Record} {s t : Mem} {d : Book}


def attach (c : Config) (d : Book) (i : ℕ) : Config :=
  {c with registry := d,extra := moreExtra c.extra (.line i)}

def cell (d : Book) (i : ℕ) : Record :=
  Function.update (fun _ => .nil) 4 (.ptr (d.nodes.address (.line i)))

def allocate : Routine 14 6 :=
  .seq 13 (Arena.blankPtr (R:=10) (F:=4) 0) (register false)

def blank (h : Rows 6) := h.insert (fresh h) (fun _ => .nil)

theorem blank_keys (h : Rows 6) : (blank h).keys=insert (fresh h) h.keys := addKey ..

theorem allocate_runs (s : Registry.Native.Mem) (old : Registry.Native.At c.registry c.extra s.heap db)
    (closed : Registry.Native.Closed c.registry db) (unused : ¬ c.line i) :
    let r := fresh s.heap
    ∃t d,allocate.Runs s t 53 (s.size+5) ∧
      Enrol.Extended c (.line i) r (blank s.heap) t.heap db d (fun _ => .nil) (s.reg 1) (s.reg 2) ∧
      t.reg 0=.ptr r := by
  let r := fresh s.heap
  let a : Registry.Native.Mem := ⟨Function.update s.reg 0 (.ptr r),blank s.heap⟩
  have first : (Arena.blankPtr (R:=10) (F:=4) 0).Runs s a 1 (s.size+1) :=
    Arena.blankPtr_runs s 0
  have away : r∉storage c.registry := fun m => fresh_free _ (BucketMemory.Native.storage_live old m)
  have at_ : Registry.Native.At c.registry c.extra a.heap db := by
    apply old.mono
    intro j x hx
    exact Finmap.lookup_insert_of_ne _ (fun (eq : loc c.registry j x=r) => away (eq ▸ loc_mem _ hx _))
  obtain ⟨t,d,run,add,handle⟩ := Enrol.register_ref (u:=.line i) (c:=c)
    a at_ closed unused away (fun _ => .nil) (Finmap.lookup_insert _) rfl
  have cap := first.output_size
  exact ⟨t,d,(Routine.seq_runs 13 first run).mono le_rfl (by omega),add,handle⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
