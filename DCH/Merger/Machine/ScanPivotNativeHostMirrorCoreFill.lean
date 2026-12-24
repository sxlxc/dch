module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreStock
import Mathlib.Tactic

/-! Write and charge every field of each fresh record, retaining the rest of the heap. -/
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

open FingerTree.Code.Flow
namespace Plan

variable {id : Map} {ls : List Label} {rs : Entries} {cost : ℕ} {u : Storage}

/-- The address in a write request is the returned allocation handle.
Charge nine field writes, a request read and a step along the stream. -/
inductive Fill (k : Storage) (id : Map) : Entries → Storage → ℕ → Prop
  | nil : Fill k id [] k 1
  | cons {u t rs l row} : Fill k id rs u t → id l∈u.keys →
      Fill k id ((l,row)::rs) (u.insert (id l) row) (t+11)

theorem Fill.keys (run : Fill k id rs u cost) : u.keys=k.keys := by
  induction run with
  | nil => rfl
  | cons _ live ih => rw [insertKeys,Finset.insert_eq_of_mem live,ih]

theorem fill (live : ∀x∈rs.map Prod.fst,id x∈k.keys) : ∃u,Fill k id rs u (11*rs.length+1) := by
  induction rs with
  | nil => exact ⟨k,.nil⟩
  | cons z rs ih =>
    obtain ⟨u,run⟩ := ih fun _ m => live _ (.tail _ m)
    have on := live z.1 List.mem_cons_self
    rw [←run.keys] at on
    rw [List.length_cons,show 11*(rs.length+1)+1=11*rs.length+1+11 by omega]
    exact ⟨_,.cons run on⟩

theorem Fill.unchanged (run : Fill k id rs u cost) (out : ∀x∈rs.map Prod.fst,i≠id x) :
    u.lookup i=k.lookup i := by
  induction run with
  | nil => rfl
  | cons _ _ ih =>
    rw [Finmap.lookup_insert_of_ne _ (out _ List.mem_cons_self)]
    exact ih fun _ m => out _ (.tail _ m)

theorem Fill.loaded (run : Fill k id rs u cost) (unique : (rs.map Prod.fst).Nodup)
    (inj : ∀x∈rs.map Prod.fst,∀y∈rs.map Prod.fst,id x=id y → x=y) :
    Loaded u id rs := by
  induction run with
  | nil => simp [Loaded]
  | @cons u t rs l row tail live ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp unique
    have later := ih nd (fun _ mx _ my => inj _ (.tail _ mx) _ (.tail _ my))
    intro z m
    rcases List.mem_cons.mp m with rfl|mem
    · simp
    have mx : z.1∈rs.map Prod.fst := List.mem_map_of_mem mem
    have ne : id z.1≠id l := fun eq =>
      away ((inj _ (.tail _ mx) _ List.mem_cons_self eq) ▸ mx)
    rw [Finmap.lookup_insert_of_ne _ ne]
    exact later _ mem

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
