module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverTransport
import Mathlib.Tactic

/-! Store a suspended body alongside the full root needed for a later restart and cut. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

open Ordinary Historical
variable {ix : Ordinary.Index} {ps : PayloadState X} {spent : ℕ}

theorem row_mem (xs : List ℕ) (i : ℕ) : member xs (row xs i) := by
  cases i with
  | zero => trivial
  | succ i =>
    by_cases lt : i<xs.length
    · rw [row_real lt]
      exact List.getElem_mem ..
    rw [row,List.getElem?_eq_none (by omega)]
    trivial

theorem source_rows (v : Loaded xs ix spent (numericToken ps)) :
    Covers xs ix.finger.body.rows := by
  obtain ⟨_,_,_,_,_,_,_,valid⟩ := v
  intro a m
  obtain ⟨i,hit,rfl⟩ := List.mem_iff_getElem.mp m
  rw [valid.seq.2 i hit]
  exact row_mem _ _

structure Parked (h : Storage) (base : Finset ℕ) (xs : List ℕ) (ix : Ordinary.Index)
    (root cursor : Word) : Prop where
  segment : Segment h xs
  full : Stored h xs (.rise ix.tree) root
  tree : Private h base root
  body : Stored h xs ix.finger.body cursor
  branch : Private h base cursor
  lower : member xs ix.finger.base

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
