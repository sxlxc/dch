module

public import DCH.Parametric.TicketTreePublish
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Save the root before the read-only search and restore it on both paths.
The same counters and coordinates are available to allocate a new key. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


def prepare : Code := ops [.assignment (.copy 0 11),.assignment (.clear 12),.assignment (.clear 15)]
def restore : Code := assign (.copy 11 0)
def find : Routine 16 4 := .seq 0 (prepare.code 0) (.seq 0 seek (restore.code 0))

structure Input (s : Mem) (b : TicketBook) (d : Directory) (p : Point) : Prop where
  rt : s.reg 0=root d.tree
  coord : args (s.reg 6) (s.reg 13) (toLex p)
  id : s.reg 8=.scalar b.next
  power : s.reg 14=.scalar (Perturb.serialExponent 3 b.next)

theorem find_runs {d b p} (s : Mem) (rep : At s.heap d b) (arg : Input s b d p) :
    ∃ u,find.Runs s u (fee d.tree.depth+9) s.size ∧ u.heap=s.heap ∧
      Input u b d p ∧ u.reg 15=.nil ∧ result d.ids d.read (u.reg 5) (query d.read (toLex p) d.tree) := by
  let a := ((s.put 11 (s.reg 0)).put 12 .nil).put 15 .nil
  have init : prepare.exec s=some a := rfl
  obtain ⟨t,go,keep,res⟩ := seek_runs (read:=d.read) d.tree a rep.index.table rep.index.references
    rep.index.stored arg.coord arg.rt rfl rfl
  let u := t.put 0 (t.reg 11)
  have last : restore.exec t=some u := rfl
  have run := Routine.seq_runs 0 (prepare.sound 0 init).1 (Routine.seq_runs 0 go (restore.sound 0 last).1)
  have sz : t.size=s.size := congrArg (fun h => h.keys.card) keep.1
  have same (j : Fin 16) (hj : 6≤j.val) (ne : j≠12) : u.reg j=a.reg j :=
    (Function.update_of_ne (by omega : j≠0) ..).trans (keep.2 _ hj ne)
  refine ⟨u,run.mono ?_ ?_,keep.1,⟨?_,?_,?_,?_⟩,same 15 (by decide) (by decide),res⟩
  · change 6+1+(fee d.tree.depth+1+1)≤_
    omega
  · change max s.size (max s.size t.size)≤_
    rw [sz];simp
  · change t.reg 11=_
    exact (keep.2 11 (by decide) (by decide)).trans arg.rt
  · rw [same 6 (by decide) (by decide),same 13 (by decide) (by decide)]
    exact arg.coord
  · exact (same 8 (by decide) (by decide)).trans arg.id
  · exact (same 14 (by decide) (by decide)).trans arg.power

end DCH.Parametric.Outer.Catalog.TicketTree
