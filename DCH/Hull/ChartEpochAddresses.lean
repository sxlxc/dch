module

public import DCH.Hull.ChartTicketRetire
import Mathlib.Tactic

/-! Match a primary insertion address to the newly allocated live row.
Erasure leaves the address map intact. The dictionary may retain older
addresses for dead points, including across later insertions. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open scoped Classical

variable {scope : Option (Finset ℕ)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a : Tagged hs hp j} {h k : Rows 6} {v : Image a}
  {H : Header K} {ticket : ℕ} {r : Row} {s u : Memory K 6}
  {addr : Address → ℕ} {p : Point}

theorem empty_locations (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V D) (j : ℕ)
    (v : Image (Tagged.init hs hp j).ret) (addr : Address → ℕ) :
    Registry.Locations _ v addr := by
  constructor <;> intro p i lookup <;> change none=some i at lookup <;> contradiction

def assignAddress (a : Tagged hs hp j) (addr : Address → ℕ) (s : Memory K 6) :=
  Function.update addr a.data.count (s.heap.keys.sup Nat.succ)

theorem locations_insert (named : Registry.Locations a v addr) {big room fresh}
    {z : Image (a.add p big room fresh).ret}
    (step : Bound H v p s h ticket r z u k scope) :
    Registry.Locations _ z (assignAddress a addr s) := by
  have nd := step.mounted.roster.nodup
  rw [step.order] at nd
  exact named.add p big room fresh step.order step.values (List.nodup_cons.mp nd).1

theorem locations_publish (named : Registry.Locations a v addr) {big room fresh}
    {z : Image (a.add p big room fresh).ret} (_step : Bound H v p s h ticket r z u k scope)
    {d : TicketTree.Directory} (prior : TicketTree.Matches d a.data.owners addr)
    (coord : d.coord ticket=p) (active : ticket∈d.ids) :
    TicketTree.Matches (d.bind ticket (.ptr (s.heap.keys.sup Nat.succ)))
      (a.add p big room fresh).ret.data.owners (assignAddress a addr s) := by
  rw [(Registry.add_index a p big room fresh).2.1]
  have update := prior.publish coord active a.data.count (assignAddress a addr s)
    (fun q i _ hit => Function.update_of_ne (named.below q i hit).ne ..)
  simpa only [assignAddress,Function.update_self] using update

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
