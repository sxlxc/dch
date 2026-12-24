module

public import DCH.Hull.ChartSlotGroveReserve
public import DCH.Hull.ChartSlotPackedExecute
import Mathlib.Tactic

/-! Every active block in a chart has a root with its full hierarchy of physical mergers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Outer Catalog
variable {V : Type} {D' : ℕ → ℕ} {hp : VerticalHeap V D'}
  {db : Slot.Table (epochHeight j)} {m : Rows 6}

def Cover (v : Tagged hs hp j) (d : JoinDelete.Physical.Directory)
    (db : Slot.Table (epochHeight j)) (m : Rows 6) (H : Rows 9) :=
  ∀u∈v.data.frame.epoch.head.ranks.flatten,
    Rooted hs m.keys d H (content m db u).block (v.data.frame.epoch.head.blocks.get u)

theorem Cover.more {v : Tagged hs hp j} (old : Cover v d db m H) (more : Extends H K) :
    Cover v d db m K := fun i hi => (old i hi).more more


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
