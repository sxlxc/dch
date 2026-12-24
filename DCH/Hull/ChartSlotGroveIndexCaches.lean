module

public import DCH.Hull.ChartSlotGroveIndexOwnership
import Mathlib.Tactic

/-! Both exact cached mergers share a protected frame disjoint from both public strips and the old horizontal levels. -/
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

def bottomRows (v : Layer hs ranks d p H) (P Q : List Vertex) (loc : Point → ℕ) :=
  let c := v.pair.fork.lowerCache
  Internal v.pair.fork.childDir c.l c.r P Q v.after loc

def topRows (v : Layer hs ranks d p H) (P Q : List Vertex) (loc : Point → ℕ) :=
  let c := v.pair.fork.upperCache
  Internal v.pair.fork.topDir c.l c.r P Q (side (v.lines.erase p)) loc

structure Caches (v : Layer hs ranks d p H) (entry current : Rows 9)
    (X Y A B P Q U V : List Vertex) (loc name : Point → ℕ) : Prop where
  low : let cache := v.pair.fork.lowerCache
        Compact.Stored d v.pair.fork.childDir cache.l cache.r P Q v.after loc current
  marks : Anchors current P Q A B
  high : let cache := v.pair.fork.upperCache
         Compact.Stored d v.pair.fork.topDir cache.l cache.r U V (side (v.lines.erase p)) name current
  previous : ∀i,(bottomRows v P Q loc i ∨ topRows v U V name i) → i∈entry.keys → i∈sleeping v
  reserved : ∀i,(bottomRows v P Q loc i ∨ topRows v U V name i) →
    i∉publicNodes v ∧ i∉(X++Y).map Merger.Physical.Cell.addr
  separate : ∀i,bottomRows v P Q loc i → ¬topRows v U V name i

theorem stamped (prior : Backing v a loc A B) (update : Scanned a.heap t.heap X)
    (state : Compact.Stored d v.pair.fork.childDir (lowerRows).l (lowerRows).r P Q v.after loc t.heap) :
    Anchors t.heap P Q A B := by
  obtain ⟨E,F,before,anchors⟩ := prior
  obtain ⟨_,x⟩ := before.1.index
  obtain ⟨_,y⟩ := state.1.index
  have lhs := same_cells (update.thread x.roots.leftSource) y.roots.leftSource
  have rhs := same_cells (update.thread x.roots.rightSource) y.roots.rightSource
  subst E F
  exact anchors_copy anchors fun _ _ => update.2.2 _ _ (by decide) (by decide)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
