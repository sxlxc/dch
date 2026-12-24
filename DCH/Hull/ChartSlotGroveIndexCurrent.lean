module

public import DCH.Hull.ChartSlotGroveIndexTags
public import DCH.Hull.ChartSlotGroveIndexInstalled
import Mathlib.Tactic

/-! Recover every private header tag after the public splices and downward rewiring. -/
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

def Tags (v : Layer hs ranks d p H) (J : Rows 9) :=
  let c := v.pair.fork.lowerCache
  let e := v.pair.fork.upperCache
  (∀i∈[v.pair.fork.childDir,c.l,c.r],Wire.word J i 0=some .nil) ∧
    (∀i∈[v.pair.fork.topDir,e.l,e.r],Wire.word J i 0=some .nil) ∧
    Wire.word J v.pair.fork.childDir 2=some .nil ∧ Wire.word J v.pair.fork.topDir 2=some .nil

theorem Caches.tags {lo up : Point → ℕ} {pre post lhs rhs : List Vertex}
    (saved : Caches v s.heap c.heap X Y A B P Q U V loc name)
    (res : Resolved v w s u skipped)
    (low : Lower v s a skipped loc) (heap : b.heap=a.heap) (high : Upper v b u name)
    (put : Patched v w s u t X Y lo up pre post lhs rhs K)
    (scan : Scanned t.heap c.heap (X++Y)) : Tags v c.heap := by
  obtain ⟨one,two⟩ := active_tags res.old low heap high
  have both (i) (hi : bottomRows v P Q loc i ∨ topRows v U V name i) (f) :
      Wire.word c.heap i f=Wire.word u.heap i f := by
    obtain ⟨avoid,free⟩ := saved.reserved i hi
    have stable := scan.2.1 _ free
    rw [publicNodes,put.input.bottom,put.input.top,List.mem_append,not_or] at avoid
    rw [List.map_append,List.mem_append,not_or] at free
    rw [Wire.word,FingerTree.Code.read,stable]
    exact (put.upper.away _ avoid.2 free.2 f).trans (put.lower.away _ avoid.1 free.1 f)
  exact ⟨fun i hi => (both i (.inl (.inl hi)) 0).trans
      (one i hi 0 (.inl rfl) .nil (v.index.lower_zero _ hi)),
    fun i hi => (both i (.inr (.inl hi)) 0).trans
      (two i hi 0 (.inl rfl) .nil (v.index.upper_zero _ hi)),
    (both _ (.inl (.inl List.mem_cons_self)) 2).trans
      (one _ List.mem_cons_self 2 (.inr rfl) .nil v.index.lower_empty),
    (both _ (.inr (.inl List.mem_cons_self)) 2).trans
      (two _ List.mem_cons_self 2 (.inr rfl) .nil v.index.upper_empty)⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
