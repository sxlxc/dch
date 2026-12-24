module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreLabels
import Mathlib.Tactic

/-! Reserve one fresh machine row per stream entry. Track all returned pointers and the exact increase in heap size. -/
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

/-- A right-to-left allocation pass. The map indexes the returned pointers
in this proof. An allocation never searches this map or inspects a label. -/
inductive Stock (h : Storage) (id : Map) : List Label → Storage → ℕ → Prop
  | nil : Stock h id [] h 1
  | cons {x xs k t} : Stock h id xs k t → id x∉k.keys →
      Stock h id (x::xs) (k.insert (id x) (fun _ => .nil)) (t+3)

theorem Stock.rename {j : Map} (run : Stock h id ls k cost) (agree : ∀x∈ls,id x=j x) :
    Stock h j ls k cost := by
  induction run with
  | nil => constructor
  | @cons x xs k t tail fresh ih =>
    have eq := agree x List.mem_cons_self
    rw [eq] at fresh ⊢
    exact .cons (ih fun _ m => agree _ (.tail _ m)) fresh

theorem stock (h : Storage) (unique : ls.Nodup) :
    ∃id k,Stock h id ls k (3*ls.length+1) := by
  induction ls with
  | nil => exact ⟨fun _ => 0,h,.nil⟩
  | cons x xs ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp unique
    obtain ⟨id,k,run⟩ := ih nd
    let a := k.keys.sup Nat.succ
    let j := Function.update id x a
    have old : ∀y∈xs,id y=j y := fun y m =>
      (Function.update_of_ne (show y≠x by rintro rfl;exact away m) _ _).symm
    have free : j x∉k.keys := by
      simp only [j,Function.update_self]
      intro m
      exact Nat.not_succ_le_self a (Finset.le_sup (f:=Nat.succ) m)
    rw [List.length_cons,show 3*(xs.length+1)+1=3*xs.length+1+3 by omega]
    exact ⟨j,_,.cons (run.rename old) free⟩

structure Reserved (h : Storage) (id : Map) (ls : List Label) (k : Storage) : Prop where
  old : ∀i∈h.keys,k.lookup i=h.lookup i
  keep : h.keys⊆k.keys
  live : ∀x∈ls,id x∈k.keys
  away : ∀x∈ls,id x∉h.keys
  inj : ∀x∈ls,∀y∈ls,id x=id y → x=y
  size : k.keys.card=h.keys.card+ls.length

theorem Stock.spec (run : Stock h id ls k cost) : Reserved h id ls k := by
  induction run with
  | nil => exact ⟨fun _ _ => rfl,fun _ m => m,by simp,by simp,by simp,rfl⟩
  | @cons x xs k t tail fresh ih =>
    have ne : ∀y∈xs,id y≠id x := fun y m eq => fresh (eq ▸ ih.live _ m)
    constructor
    · intro i m
      have diff : i≠id x := fun eq => fresh (eq ▸ ih.keep m)
      simp [Finmap.lookup_insert_of_ne,diff,ih.old _ m]
    · rw [insertKeys]
      exact ih.keep.trans (Finset.subset_insert _ _)
    · rw [insertKeys]
      intro y m
      rcases List.mem_cons.mp m with rfl|mem
      · exact Finset.mem_insert_self ..
      exact Finset.mem_insert_of_mem (ih.live _ mem)
    · intro y m
      rcases List.mem_cons.mp m with rfl|mem
      · exact fun bad => fresh (ih.keep bad)
      exact ih.away _ mem
    · intro y my z mz eq
      rcases List.mem_cons.mp my with rfl|u <;> rcases List.mem_cons.mp mz with rfl|v
      · rfl
      · exact False.elim (ne _ v eq.symm)
      · exact False.elim (ne _ u eq)
      exact ih.inj _ u _ v eq
    rw [insertKeys,Finset.card_insert_of_notMem fresh,ih.size,List.length_cons,Nat.add_assoc]

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
