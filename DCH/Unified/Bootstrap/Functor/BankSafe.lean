module

public import DCH.Unified.Bootstrap.Functor.ScrubNav
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps PolyFleet
open RecordKeys.VerticalPathMachine (nodeId)


variable (book : TicketRep12 x.tickets u.book x.root x.count x.power x.allHead x.dir)
  (rep : PrimaryRep12 J u.data.frame u.book x.dir.tkAddr x.tickets x.prim x.head x.layout)
  (nav : x.navigation u x.tickets)
  (dis : x.tickets.Disjoint x.rest) (blanks : RegistryBlanks x.nav.c x.owned)
  (six : Six x.tickets x.dir u.book.next)

include book rep nav in
theorem bank_safe : ∀ k, ChartIndex.Within x.data.keys (x.bank k) := by
  have inc : x.owned.keys ⊆ x.data.keys := by
    rw [Image.data, Finmap.keys_union]; exact Finset.subset_union_left
  have tk : x.tickets.keys ⊆ x.data.keys := Finset.Subset.trans
    (by rw [Image.owned, Finmap.keys_union]; exact Finset.subset_union_left) inc
  have md : x.layout.metadata.keys ⊆ x.data.keys := by
    rw [Image.data, rep.heap, Finmap.keys_union, Finmap.keys_union]
    exact Finset.subset_union_right.trans Finset.subset_union_right
  have root : ChartIndex.Within x.data.keys x.root := by
    rw [book.ttRootEq]
    intro a ptr
    apply tk
    rw [book.keysEqArea, TicketTree.Directory.area]
    apply Finset.mem_union_right
    cases e : x.dir.d.tree <;> rw [e] at ptr <;> simp [Columns.TreeMachine.root, Columns.TreeMachine.names] at ptr ⊢
    exact .inl ptr.symm
  have count : ChartIndex.Within x.data.keys x.count ∧ ChartIndex.Within x.data.keys x.power := by
    rcases book.ttNums with ⟨_, c, p⟩ | ⟨c, p⟩ <;> simp [ChartIndex.Within, c, p]
  have allHead : ChartIndex.Within x.data.keys x.allHead := by
    obtain ⟨_, _, names, eq⟩ := book.spine12
    intro a ptr
    apply tk
    rw [← names]
    exact List.mem_toFinset.mpr (Arena.front_mem (ptr.symm.trans eq))
  have anchor := md (Finmap.mem_keys.mpr rep.anchor_mem)
  have head : x.layout.header ∈ x.data.keys := md (by rw [rep.keys]; simp [Layout.spine])
  have last : ChartIndex.Within x.data.keys x.last := by
    intro a ptr
    unfold Image.last at ptr
    cases e : x.layout.buckets.reverse with
    | nil =>
      rw [e] at ptr
      exact (Word.ptr.inj ptr) ▸ head
    | cons i is =>
      rw [e, Arena.front_cons] at ptr
      cases ptr
      apply md
      have hi : a ∈ x.layout.buckets := List.mem_reverse.mp (by rw [e]; exact List.mem_cons_self)
      rw [rep.keys]; simp [Layout.spine, hi]
  have nodes : ChartIndex.Within x.data.keys x.nav.nodes := by
    rw [nav.nodeArHead]
    intro k ptr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (Arena.front_mem ptr.symm)
    have live := nav.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hv
    have resident : x.nav.addr v ∈ x.nav.res := by
      rw [nav.resEq]; exact Finset.mem_image_of_mem _ live
    obtain ⟨_, _, ⟨_, read, _⟩, _⟩ := S.header_mem (nav.bkt.fleet.slots _ resident)
    exact inc (Finmap.mem_of_lookup_eq_some read)
  have line : ChartIndex.Within x.data.keys x.lineHead := by
    rw [nav.lineArHead]
    intro k ptr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (Arena.front_mem ptr.symm)
    exact inc (nav.bkt.regIn none _ ((nav.liveLines i).mpr
      (nav.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi)))
  have query : ChartIndex.Within x.data.keys x.nav.root := by
    obtain ⟨_, inside, within, _⟩ := nav.closed_root
    rw [Barrier.projectN_keys] at inside
    exact fun k ptr => inc (inside (within k ptr))
  intro k
  fin_cases k
  · exact root
  · exact count.1
  · exact count.2
  · exact allHead
  · exact fun a ptr => (Word.ptr.inj ptr) ▸ head
  · exact fun a ptr => (Word.ptr.inj ptr) ▸ anchor
  · exact last
  · exact nodes
  · exact line
  · exact query
  all_goals simp [ChartIndex.Within, Image.bank]

end DCH.Unified.Bootstrap.Functor
