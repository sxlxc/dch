module

public import DCH.Parametric.TicketTreePrice
public import DCH.Machine.ArenaProjection
public import DCH.Machine.ClearRegisters
import Mathlib.Tactic

/-! Only dictionary nodes and immutable payloads are reachable through
the tree. Everything else is protected, even on a shared chart heap. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


open Protection
def Directory.area (d : Directory) := d.ids ∪ names d.tree

theorem Change.outside {h k d e} (c : Change h k d e) {i} (live : i∈h.keys)
    (miss : i∉d.area) : k.lookup i=h.lookup i ∧ i∉e.area := by
  obtain ⟨ids,tree⟩ := Finset.notMem_union.mp miss
  obtain ⟨eq,out⟩ := c.kept i tree live
  exact ⟨eq,Finset.notMem_union.mpr ⟨c.extra i live ids,out⟩⟩

theorem root_safe (t : Tree) {D : Finset ℕ} (ok : Disjoint D (names t)) : Avoid D (root t) := by
  cases t with
  | nil => exact nil_avoids D
  | node c l v r =>
    exact (ptr_avoids ..).mpr (fun mem => Finset.disjoint_left.mp ok mem (by simp [names]))

theorem tree_safe {h : Rows} {ids D : Finset ℕ} {t : Tree} (table : Disjoint D ids)
    (ok : Disjoint D (names t)) (tree : Stored h t) (refs : References ids t)
    {i v} (mem : i∈names t) (rd : h.lookup i=some v) : Values D v := by
  induction tree with
  | nil => simp [names] at mem
  | @node c l y r read left right il ir =>
    obtain ⟨⟨a,ha,data⟩,ll,rr⟩ := refs
    have dl : Disjoint D (names l) := ok.mono_right (by intro i h;simp [names,h])
    have dr : Disjoint D (names r) := ok.mono_right (by intro i h;simp [names,h])
    rcases Finset.mem_insert.mp mem with eq|below
    · subst i
      rw [Option.some.inj (rd.symm.trans read)]
      intro j
      fin_cases j
      · change Avoid D (colorWord c)
        cases c <;> simp [colorWord]
      · change Avoid D y.data
        rw [data,ptr_avoids]
        exact fun m => Finset.disjoint_left.mp table m ha
      · exact root_safe l dl
      · exact root_safe r dr
    · exact (Finset.mem_union.mp below).elim (il dl ll) (ir dr rr)

theorem At.guard {d b} {s : Work} (rep : At s.heap d b)
    (links : ∀ i∈d.ids,Avoid (s.heap.keys \ d.area) (d.owner i))
    (regs : Values (s.heap.keys \ d.area) s.reg) : Guard (s.heap.keys \ d.area) s := by
  refine ⟨Finset.sdiff_subset,regs,?_⟩
  intro i row out rd
  have mem : i∈d.area := by
    by_contra h
    exact out (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd,h⟩)
  have ds : Disjoint (s.heap.keys \ d.area) d.area :=
    Finset.disjoint_left.mpr (fun _ hx => (Finset.mem_sdiff.mp hx).2)
  obtain ⟨ids,nodes⟩ := Finset.disjoint_union_right.mp ds
  rcases Finset.mem_union.mp mem with payload|node_
  · rw [Option.some.inj (rd.symm.trans (rep.rows i payload))]
    intro j;fin_cases j <;> first | exact scalar_avoids _ _ | exact links i payload
  · exact tree_safe ids nodes rep.index.stored rep.index.references node_ rd
end DCH.Parametric.Outer.Catalog.TicketTree
