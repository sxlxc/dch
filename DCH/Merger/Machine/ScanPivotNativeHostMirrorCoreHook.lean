module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreFill
import Mathlib.Tactic

/-! Install binding pointers in paired source and binding streams. -/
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

variable {root room : Point → ℕ} {ms : List MarkedVertex}

/-- Advance the source cursor and the binding cursor together. Each step
reads the stable handle's bridge room and writes its eighth field. -/
inductive Hook (k : Storage) (id : Map) (root room : Point → ℕ) :
    List MarkedVertex → Storage → ℕ → Prop
  | nil : Hook k id root room [] k 1
  | cons {v vs u t} : Hook k id root room vs u t →
      read u (root v.p) 7=some (.ptr (room v.p)) → room v.p∈u.keys →
      Hook k id root room (v::vs) (setField u (room v.p) 8 (.ptr (id (.binding v.p)))) (t+5)

theorem Hook.keys (run : Hook k id root room ms u cost) : u.keys=k.keys := by
  induction run with
  | nil => rfl
  | cons _ _ _ ih => rw [set_keys,ih]

theorem Hook.outside (run : Hook k id root room ms u cost) (off : ∀v∈ms,i≠room v.p) :
    u.lookup i=k.lookup i := by
  induction run with
  | nil => rfl
  | cons _ _ _ ih =>
    have ne := off _ List.mem_cons_self
    have rest := ih fun _ m => off _ (.tail _ m)
    unfold setField
    split
    · exact rest
    rw [Finmap.lookup_insert_of_ne _ ne,rest]

theorem Hook.other (run : Hook k id root room ms u cost) (i : ℕ) (f : Fin 9) (nf : f≠8) :
    read u i f=read k i f := by
  induction run with
  | nil => rfl
  | cons _ _ live ih => simp [set_read live,nf,ih]

theorem Hook.all (run : Hook k id root room ms u cost)
    (inj : ∀v∈ms,∀w∈ms,room v.p=room w.p → v.p=w.p) :
    ∀v∈ms,read u (room v.p) 8=some (.ptr (id (.binding v.p))) := by
  induction run with
  | nil => simp
  | @cons y ys u t tail addr live ih =>
    have rest := ih (fun _ m _ n => inj _ (.tail _ m) _ (.tail _ n))
    intro v m
    rw [set_read live]
    by_cases eq : room v.p=room y.p
    · simp [inj _ m _ List.mem_cons_self eq]
    have mem := (List.mem_cons.mp m).resolve_left (by rintro rfl; exact eq rfl)
    simp [eq,rest v mem]

theorem hook (id : Map)
    (arrive : ∀v∈ms,read k (root v.p) 7=some (.ptr (room v.p)) ∧ room v.p∈k.keys) :
    ∃u,Hook k id root room ms u (5*ms.length+1) := by
  induction ms with
  | nil => exact ⟨k,.nil⟩
  | cons v vs ih =>
    obtain ⟨u,run⟩ := ih fun _ m => arrive _ (.tail _ m)
    obtain ⟨addr,live⟩ := arrive _ List.mem_cons_self
    rw [←run.other _ 7 (by decide)] at addr
    rw [←run.keys] at live
    rw [List.length_cons,show 5*(vs.length+1)+1=5*vs.length+1+5 by omega]
    exact ⟨_,.cons run addr live⟩

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
