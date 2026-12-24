module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverTower
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamGrowth
import Mathlib.Tactic

/-! Installing the search tree preserves the source neighbours, point payloads and public locators read by the probe. -/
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

theorem grow (ex : Physical.Extends h k) : Grows h k := by
  refine ⟨ex.keys,?_⟩
  intro i m f
  obtain ⟨v,r⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp m))
  simp [FingerTree.Code.read,r,ex _ _ r]

private theorem keep_map {α β : Type} {ls : List α} {f : α→β} {a b : ℕ→Option β}
    (prior : xs.map a=ls.map (some ∘ f))
    (save : ∀i x,a i=some x → b i=some x) : xs.map b=ls.map (some ∘ f) := by
  rw [←prior]
  apply List.map_congr_left
  intro i hi
  have mem : a i∈ls.map (some ∘ f) := prior ▸ List.mem_map_of_mem hi
  obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
  exact (save _ _ eq.symm).trans eq

theorem preserve (win : Direct.Junction.Window h loc sl xs) (ex : Physical.Extends h k) :
    Direct.Junction.Window k loc sl xs := by
  refine ⟨more win.segment ex,keep_map win.labels (fun _ _ => Beam.decode_grows (grow ex)),?_⟩
  exact keep_map (f:=fun q : SiteInput X => Word.ptr (loc q.p)) win.names (fun _ _ => SourceSplice.Extends.read ex)

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
