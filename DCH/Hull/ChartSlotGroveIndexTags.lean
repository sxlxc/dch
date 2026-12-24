module

public import DCH.Hull.ChartSlotGroveBothReports
import Mathlib.Tactic

/-! Directory and header tags remain valid while both replacements run. -/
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

open Merger.Physical.SharedHandle.Alignment (Item locate)
open Merger.Physical.SharedHandle.Creation (Ready)

theorem private_tags {m : FingerTree.Code.Memory} {es : List Item} {packet : List Point}
    {side : Bool} (step : Issued d s t dir ll rr A B es I side p packet skipped loc)
    (src : Merger.Physical.SharedHandle.Creation.Ready m I dir ll rr A B es) : HeaderFields s.heap t.heap dir ll rr := by
  obtain ⟨a,heap,out⟩ := step.outcome
  intro i hi f hf z rd
  have off : i∉I.visible.map (locate es) := by
    intro hit
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
    obtain ⟨nl,nr,nd⟩ := src.indexed.privateHeaders _
      (Compact.points_of_ready src (upperVertices_subset _ (mem_upperChain.mp hq)))
    simp [nl,nr,nd] at hi
  apply out.headers i hi f hf z
  rw [heap,Merger.Physical.PaperReplace.public_frame _ _ _ _ _ (.inl off)]
  exact rd

local notation "bottom" => v.pair.fork.childDir
local notation "upper_" => v.pair.fork.topDir

theorem active_tags (old : Dormant v s.heap w) (low : Lower v s t skipped loc)
    (heap : b.heap=t.heap) (high : Upper v b u name) :
    HeaderFields H u.heap bottom (lowerRows).l (lowerRows).r ∧
    HeaderFields H u.heap upper_ (upperRows).l (upperRows).r := by
  constructor
  · intro i hi f hf z rd
    have part : i∈(lowerRows).rows :=
      List.mem_append_left _ (List.mem_append_left _ hi)
    have addr := old.private_ (List.mem_append_left _ part) f
    have kept := private_tags low old.lower_ready i hi f hf z (addr.trans rd)
    have live : i∈b.heap.keys := heap.symm ▸ read_live kept
    rw [FingerTree.Code.read,high.frame _ live (v.pair.fork.cacheSeparate part),heap]
    exact kept
  · intro i hi f hf z rd
    have part : i∈(upperRows).rows :=
      List.mem_append_left _ (List.mem_append_left _ hi)
    have addr := old.private_ (List.mem_append_right _ part) f
    apply private_tags high (upper_ready old low) i hi f hf z
    rw [heap,FingerTree.Code.read,low.frame _ (read_live (addr.trans rd))
      (fun h => v.pair.fork.cacheSeparate h part)]
    exact addr.trans rd

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
