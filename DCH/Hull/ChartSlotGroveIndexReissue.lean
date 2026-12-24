module

public import DCH.Hull.ChartSlotGroveIndexOperands
public import DCH.Hull.ChartSlotGroveIndexSlots
public import DCH.Hull.ChartSlotGrovePortalDescend
import Mathlib.Tactic

/-! Recover the source identities, downward side tags and locator publication at one updated level. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)
open Merger.Physical (Cell)

theorem CacheView.reissue {cache : Wire.SourcesAt J (inputsAt false S T) dir} {l r : ℕ}
    (view : CacheView cache ll rr P Q loc)
    (current : Compact.Stored d dir ll rr P Q (inputsAt false S T) loc J)
    (shape : Operands d S T A B) (sep : Disjoint S T)
    (root : JoinLevel.Root J node dir l r X) (hull : JoinVisibility.HullList d J (S∪T) X)
    (rows : OverLevel J node X) (down : Below J A B X)
    (field : ∀x∈X,Wire.word J x.addr 3=some (.ptr (loc x.point))) :
    (cache.a++cache.b).map Cell.base=(A++B).map Cell.base ∧
    (∀x∈X,Wire.Matched J (pair A B) x ∧ Wire.word J x.addr 2=some (.ptr node)) ∧
    (∀x∈X,Wire.Published J x.point node x.addr (locate cache.entries x.point) dir) := by
  have publish (x : Vertex) (hx : x∈X) :
      Wire.Published J x.point node x.addr (locate cache.entries x.point) dir := by
    apply view.published current root _ (field x hx)
    rw [JoinDelete.inputsAt_visible,←hull.points];exact List.mem_map_of_mem hx
  refine ⟨?_,shape.matched (cache:=cache) sep down publish
    (fun _ h => (rows.2 _ h).1.level),publish⟩
  rw [view.2.2.1,view.2.2.2.1]
  exact shape.copied current

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
