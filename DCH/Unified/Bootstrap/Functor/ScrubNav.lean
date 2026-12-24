module

public import DCH.Unified.Bootstrap.Functor.NavUpper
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

include book rep nav dis blanks six in
theorem scrub_nav : x.navigation u x.layout.clean ∧
    Closed10 (x.layout.clean ∪ x.rest).keys (x.layout.clean ∪ x.rest) := by
  obtain ⟨_, _, _, _, path⟩ := rep.path
  obtain ⟨_, _, _, keys, proj, same⟩ := path.info
  have clean := book.updateExtra keys proj
  have sep : x.layout.clean.Disjoint x.rest := fun i hi => dis i
    (Finmap.mem_keys.mp (keys ▸ Finmap.mem_keys.mpr hi))
  have hn : x.navigation u x.layout.clean := by
    refine move_nav nav dis sep keys.symm.subset clean.closed6 (points_extra same)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro i _ w rd
    obtain ⟨v, read, keep⟩ := same _ _ rd
    exact ⟨v, read, keep 6 (by decide) (by decide) (by decide)⟩
  have br : RegistryBlanks x.nav.c (x.layout.clean ∪ x.rest) := by
    apply blanks.copy
    intro k ref live
    have hit : Registry.Native.loc x.nav.c k ref ∈ x.rest.keys := by
      rw [nav_parts nav dis]
      exact Finset.mem_union_left _ (reg_struct live)
    have mem := Finmap.mem_keys.mp hit
    unfold Image.owned
    rw [Finmap.lookup_union_right (fun h => sep _ h mem),
      Finmap.lookup_union_right (fun h => dis _ h mem)]
  refine ⟨hn, nav_closed10_of_metadata hn (Finset.Subset.refl _) ?_
    (registry_upper hn br (Finset.Subset.refl _))⟩
  intro i w rd f hf a ptr
  obtain ⟨s, t, z⟩ := rep.reset i w rd
  have hi : f = 6 ∨ f = 7 ∨ f = 8 ∨ f = 9 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> simp [s, t, z] at ptr
  exact ticket_pointer hn (six.preserve same keys) (Finset.Subset.refl _) rd a ptr

end DCH.Unified.Bootstrap.Functor
