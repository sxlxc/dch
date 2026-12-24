module

public import DCH.Hull.ChartSlotGroveIndexReturning
import Mathlib.Tactic

/-! Installation of the public chains and downward links preserves both private caches and their updated anchor tables. -/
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

variable {H' : Rows 9}

theorem Caches.transport
    (saved : Caches v H' J X Y A B P Q U V loc name)
    (frame : ∀i,(bottomRows v P Q loc i ∨ topRows v U V name i) →
      ∀f,Wire.word K i f=Wire.word J i f)
    (coords : ∀c,Base J c → Base K c) :
    Caches v H' K X Y A B P Q U V loc name :=
  ⟨stored_copy saved.low (fun _ hi => frame _ (.inl hi)) coords,
    anchors_copy saved.marks (fun _ hi => frame _ (.inl (.inr (.inl hi))) _),
    stored_copy saved.high (fun _ hi => frame _ (.inr hi)) coords,
    saved.previous,saved.reserved,saved.separate⟩

theorem Caches.install {lo up : Point → ℕ} {pre post lhs rhs : List Vertex}
    (saved : Caches v s.heap u.heap X Y A B P Q U V loc name)
    (put : Patched v w s u t X Y lo up pre post lhs rhs K)
    (scan : Scanned t.heap c.heap (X++Y)) :
    Caches v s.heap c.heap X Y A B P Q U V loc name := by
  apply saved.transport
  · intro i hi f
    obtain ⟨avoid,free⟩ := saved.reserved i hi
    have stable := scan.2.1 _ free
    rw [publicNodes,put.input.bottom,put.input.top,List.mem_append,not_or] at avoid
    rw [List.map_append,List.mem_append,not_or] at free
    rw [Wire.word,FingerTree.Code.read,stable]
    exact (put.upper.away _ avoid.2 free.2 f).trans (put.lower.away _ avoid.1 free.1 f)
  intro y old
  have first := keeps_base put.lower put.input.first.chain put.input.returned.low.chain old
  obtain ⟨before,after⟩ := put.input.second_ready put.lower
  exact changed_base scan (keeps_base put.upper before.chain after.chain first)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
