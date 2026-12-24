module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreHouse
import Mathlib.Tactic

/-! Produce both Replace decks on one common heap with disjoint new records and combined work and space bounds. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Plan
variable {a₀ : Plan manager d} {v₁ : MarkedVertex} {g₁ : CutGuard} {k₁ : Shortcut}
local notation "cuts_" => (a₀.model.G)
local notation "board_" => (a₀.proof.slab)
local notation "path_" => (UpperChain (discretize initial_ cuts_))
local notation "side_" => (manager.source)
local notation "foot_" => (footprint (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
  (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ side_))

variable {id : Map} {edges : Incidents} {atlas : Atlas I (relocated φ manager.source)}
local notation "pub_" => (locate (book φ side_))
local notation "atRoom_" => (fun p => roomsAt φ side_ p true)

variable {l : Plan manager false} {r : Plan manager true} {t : ℕ}

structure Prepared (l : Plan manager false) (r : Plan manager true)
    (φ : Names) (h k : Storage) (t : ℕ) where
  run : Pair l r φ h k t
  left : Seated l φ k run.left emptyEdges
  right : Seated r φ k run.right emptyEdges
  separate : ∀x∈l.labels,∀y∈r.labels,run.left x≠run.right y
  frame : External manager.source φ h k
  space : k.keys.card≤h.keys.card+9*(I.left.length+I.right.length)
  time : t≤771*(I.left.length+I.right.length)+94

theorem prepare (l : Plan manager false) (r : Plan manager true) (ok : manager.Valid)
    (port : Portal side_ φ h atlas) (dis : exclusive I) :
    ∃k t,Nonempty (Prepared l r φ h k t) := by
  obtain ⟨k,t,⟨pair⟩⟩ := l.pair_runs r ok port
  have left := pair.first.correct ok port
  have right := pair.second.correct ok (left.frame.portal port)
  refine ⟨k,t,⟨⟨pair,left.coexist right port dis,right.rows,?_,
    (left.external ok).trans (right.external ok),?_,?_⟩⟩⟩
  · intro x mx y my eq
    rw [←fst_layout l pair.left emptyEdges] at mx
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
    exact right.fresh _ my (eq ▸ Finmap.mem_of_lookup_eq_some (left.rows.rows z mz))
  · have a := left.space
    have b := right.space
    simp [Inputs.side] at a b
    omega
  have a := left.time
  have b := right.time
  simp [Inputs.side] at a b
  rw [pair.charge]
  omega

def Prepared.deck (v : Prepared l r φ h k t) (port : Portal side_ φ h atlas) (d : Bool) :
    Deck manager φ k d :=
  match d with
  | false => v.left.deck (v.frame.frame.portal port)
  | true => v.right.deck (v.frame.frame.portal port)

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
