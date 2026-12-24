module

public import DCH.Hull.ChartLineCreate
import Mathlib.Tactic

/-! A repeated point still has its ticket. Follow the two links back to its descriptor without allocating a second set of incidence nodes. -/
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


def reuse : Text := ops [.read 14 4 0,.read 0 4 3]

theorem reuse_runs (s : Mem) (old : Registry.Native.At c.registry c.extra s.heap db)
    (closed : Registry.Native.Closed c.registry db) (ptr : s.reg 14=.ptr a)
    (connected : Connection c s.heap a i p) :
    ∃t,(reuse.code 0).Runs s t 4 s.size ∧ Change c c s.heap t.heap db a i p ∧
      t.reg 3=.ptr (c.registry.nodes.address (.line i)) ∧ t.reg 14=s.reg 14 := by
  obtain ⟨v,r,u,w,rd,back,read,handle,_⟩ := connected.cell
  let t := (s.put 0 (.ptr r)).put 3 (.ptr (c.registry.nodes.address (.line i)))
  have ev : reuse.exec s=some t := by
    simp [reuse,ops,Script.exec,Atom.exec,ptr,rd,back,read,handle,Store.put,t]
  have same : c.registry.nodes.live=insert (.line i) c.registry.nodes.live :=
    (Finset.insert_eq_of_mem connected.active).symm
  exact ⟨t,(reuse.sound 0 ev).1,⟨old,closed,fun j h => ⟨h,rfl⟩,fun _ _ => rfl,same,fun _ _ m => m,rfl,
    connected,fun _ _ _ => rfl,fun z h => ⟨z,h,fun _ _ => rfl⟩,Finset.Subset.refl _,
    Nat.le_add_right ..,.inl ⟨rfl,rfl⟩⟩,rfl,rfl⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
