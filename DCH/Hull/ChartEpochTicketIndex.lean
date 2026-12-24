module

public import DCH.Hull.ChartEpochTicketStore
import Mathlib.Tactic

/-! The ticket index reads the four payload fields. Rewriting a secondary pointer in field four leaves that index and the chronological roster intact. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {scope : Option (Finset ℕ)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

theorem area (old : W.Entry a v addr td a.book ⟨t.extra,h⟩ scope) (l : ℕ)
    (hit : l∈td.area ∨ l∈v.live) : l∈h :=
  hit.elim (fun h => old.indexed.index.areaKeys h) (fun h => old.mounted.roster.rows.allocated h)

theorem records (old : W.Entry a v addr td a.book ⟨t.extra,h⟩ scope)
    (stable : Buckets.Lines.Intact h after td v.live) :
    Roster.Indexed v addr after td a.book ∧ Roster.At after v.values v.links v.live := by
  have prev := old.indexed
  have idx := prev.index
  have live := old.mounted.roster
  refine ⟨⟨?_,prev.unique,prev.matches_,prev.separate,prev.names⟩,⟨?_,live.chain,live.nodup⟩⟩
  · have rows : TicketTree.Records (Arena.project after) td :=
      fun i hi => (stable.tickets i (Finset.mem_union_left _ hi)).trans (idx.rows _ hi)
    exact ⟨⟨idx.index.stored.mono (fun i hi => stable.tickets i (Finset.mem_union_right _ hi)),
      idx.index.separate,TicketTree.table_of_records rows,idx.index.references,idx.index.disjoint⟩,
      idx.model,rows,idx.count⟩
  · intro l hl
    rw [stable.roster _ hl]
    exact live.rows _ hl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
