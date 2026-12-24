module

public import DCH.Hull.ChartSlotGroveIndexInstalled
public import DCH.Hull.ChartSlotGrovePortalHigh
import Mathlib.Tactic

/-! Trace the exact two caches through the forwarded interval and the upward caller's splices. -/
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

theorem retained_caches {lo up : Point → ℕ} {pre post lhs rhs : List Vertex}
    (res : Resolved v w s u skipped)
    (low : Lower v s t skipped loc) (heap : b.heap=t.heap) (high : Upper v b u name)
    (carry : Carry v w (t.reg 0) u)
    (prior : Backing v a loc A B) (update : Scanned a.heap t.heap Z)
    (put : Patched v w s u c X Y lo up pre post lhs rhs K)
    (scan : Scanned c.heap J (X++Y)) :
    ∃P Q U V,Caches v s.heap J X Y A B P Q U V loc name := by
  obtain ⟨first,last⟩ := recovered res.old low heap high carry put.input.returned
  obtain ⟨P,Q,U,V,saved⟩ := returning res.old low heap high first last prior update
  exact ⟨P,Q,U,V,saved.install (c:=⟨c.reg,J⟩) put scan⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
