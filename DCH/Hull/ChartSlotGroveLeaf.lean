module

public import DCH.Hull.ChartSlotGroveInsert
import Mathlib.Tactic

/-! The MakeSet instruction and the saved table supply all leaf and child-frame invariants, including separation of the controller. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}


variable {J : Rows 9} {p : Point} {r b o : ℕ}

theorem new_leaf (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (more : Extends H J) (old : Over m H) (closed : Lift.Closed H) (unused : b∉H)
    (leaf : JoinDelete.Physical.Singleton.Ready J r b o p) :
    Rooted hs m.keys (withLeaf d p r b o) J (.ptr r) ((BlockState.primary hs).singleton p).ret := by
  have reserved {i} (hi : i∈m.keys) : i∈H.keys := by
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp hi
    obtain ⟨_,hit,_⟩ := old.lookup rd
    exact Finmap.mem_of_lookup_eq_some hit
  have free : r∉m.keys := by
    intro hit
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (reserved hit)
    have first := Option.some.inj ((more _ _ rd).symm.trans leaf.header)
    subst v
    obtain ⟨w,lk⟩ := Finmap.mem_iff.mp (closed r _ rd 1 o rfl)
    have link := Option.some.inj ((more _ _ lk).symm.trans leaf.occurrence)
    subst w
    exact unused (closed o _ lk 0 b rfl)
  let q := Root.grown hs d leaf
  refine ⟨present_leaf hs p,q.node,q.cells,rfl,
    .tip (at_root q) ⟨rfl,?_,?_,free,?_,?_,by simp⟩ (Finset.empty_subset _)⟩
  · rw [show ((BlockState.primary hs).singleton p).ret.lines={p} from
      (BlockState.primary hs).leaf_set p];simp
  · intro x hx
    change x∈[⟨o,b,p⟩] at hx
    obtain rfl := List.mem_singleton.mp hx
    exact Option.map_eq_some_iff.mpr ⟨_,leaf.occurrence,rfl⟩
  · intro x hx
    change x∈[⟨o,b,p⟩] at hx
    obtain rfl := List.mem_singleton.mp hx
    intro hit
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (reserved hit)
    cases Option.some.inj ((more _ _ lk).symm.trans leaf.occurrence)
    exact unused (closed o _ lk 0 b rfl)
  · exact fun _ hi => JoinDelete.Physical.JoinFork.extends_mem more (reserved hi)

theorem Cover.fresh {v : Tagged hs hp j} (old : Cover v d db m H)
    (more : Extends H J) (outside : p∉v.data.live) :
    Cover v (withLeaf d p r b o) db m J := by
  intro u hu
  apply ((old _ hu).more more).change
  intro z hz
  apply Function.update_of_ne
  intro eq
  apply outside
  rw [←eq]
  exact Lifted.slot_subset v.data.frame u hz


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
