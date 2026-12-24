module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCompact
import Mathlib.Tactic

/-! One marked row per distinct guard column suffices in both directions. -/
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

namespace Guide
open Historical GuardIndex
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "Line" => GuardSeek.Row S V G
variable {a b : SiteEnd S V G} {ss : Sites table a b} {g : Bool}

def sites (g : Bool) (ss : Sites table a b) :=
  compact (faceKey g) (orderedSites g ss)

def marker (g : Bool) (addr : SiteEnd S V G → ℕ) (p : End) : Line :=
  ⟨addr p,(face g p).1,some p⟩

def rows (g : Bool) (ss : Sites table a b) (addr : SiteEnd S V G → ℕ) :=
  (sites g ss).map (marker g addr)

theorem mem_sorted (p : End) : p∈orderedSites g ss ↔ p∈ends ss.certs ss.equalities := by
  rw [ss.index]
  cases g <;> simp [orderedSites]
  tauto

theorem archive (g : Bool) (ss : Sites table a b) (addr : SiteEnd S V G → ℕ) :
    GuardSeek.Archive g ss.certs ss.equalities (rows g ss addr) := by
  obtain ⟨sub,lt,cover⟩ := compact_spec _ _ (sorted g ss)
  have in_ (p) (m : p∈sites g ss) := (mem_sorted (g:=g) (ss:=ss) p).mp (sub.subset m)
  constructor
  · exact List.pairwise_map.mpr lt
  · intro z mz
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp mz
    exact .inr ⟨_,face_field g (in_ p m),rfl⟩
  · intro z mz
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp mz
    intro q eq
    have same : p=q := Option.some.inj eq
    subst q
    exact ⟨in_ p m,rfl⟩
  intro p mem
  obtain ⟨q,m,eq⟩ := cover p ((mem_sorted _).mpr mem)
  refine ⟨marker g addr q,List.mem_map_of_mem m,?_,rfl⟩
  change (face g q).1=(face g p).1
  cases g <;> simpa [faceKey,key] using eq.symm

theorem length (g : Bool) (ss : Sites table a b) (addr : SiteEnd S V G → ℕ) :
    (rows g ss addr).length≤ss.records.length+1 := by
  rw [rows,List.length_map]
  apply (compact_spec _ _ (sorted g ss)).1.length_le.trans
  cases g <;> simp [orderedSites]

theorem guard {addr : SiteEnd S V G → ℕ} (m : i∈(rows g ss addr).map GuardSeek.Row.addr) :
    ∃z∈rows g ss addr,z.addr=i ∧ z.guard.isSome := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  refine ⟨_,mz,rfl,?_⟩
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mz
  rfl

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
