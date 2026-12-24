module

public import DCH.Merger.Machine.ReplaceDeltaQueues
import Mathlib.Tactic

/-! Compare the short old interval and the ordered callback replies by pointer identity. There are at most 25 entries on the old side. No hash table or simultaneous geometry traversal is needed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

open Cslib.Algorithms.Lean
namespace Difference
variable {i j : ℕ} {f : Fin 9} {h k : Storage} {xs ys zs : List ℕ} {s t : Mem}

def absent (i : ℕ) : List ℕ → TimeM ℕ Bool
  | [] => do TimeM.tick 1; return true
  | j::ys => do
    TimeM.tick 4
    if i=j then return false
    absent i ys

theorem absent_spec (i : ℕ) (ys : List ℕ) :
    (absent i ys).ret=decide (i∉ys) ∧ (absent i ys).time≤4*ys.length+1 := by
  induction ys with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons j ys ih =>
    by_cases m : i=j <;> simp [absent,m,ih.1] <;> omega

def sift (ys : List ℕ) : List ℕ → TimeM ℕ (List ℕ)
  | [] => do TimeM.tick 1; return []
  | i::xs => do
    TimeM.tick 6
    let keep ← absent i ys
    let out ← sift ys xs
    if keep then return i::out else return out

def onlyIn (xs ys : List ℕ) := xs.filter fun i => decide (i∉ys)

theorem sift_spec (xs ys : List ℕ) :
    (sift ys xs).ret=onlyIn xs ys ∧
      (sift ys xs).time≤(4*ys.length+7)*xs.length+1 := by
  unfold onlyIn
  induction xs with
  | nil => exact ⟨rfl,by simp [sift]⟩
  | cons i xs ih =>
    have a := (absent_spec i ys).2
    have b := ih.2
    by_cases m : i∈ys <;> simp [sift,(absent_spec i ys).1,ih.1,m,Nat.mul_add] <;> omega

def commit (s : Mem) (old fresh : List ℕ) : TimeM ℕ Mem := do
  TimeM.tick 4
  let lost ← sift fresh old
  let born ← sift old fresh
  install s lost born

theorem committed (s : Mem) (xs ys : List ℕ) (small : xs.length≤25)
    (live : ∀i∈xs++ys,i∈s.heap.keys) (old : xs.Nodup) (new_ : ys.Nodup) :
    Queued s (commit s xs ys).ret (onlyIn xs ys) (onlyIn ys xs) ∧
      (commit s xs ys).time≤217*ys.length+315 := by
  have sub : (onlyIn xs ys).Sublist xs := List.filter_sublist
  have sub' : (onlyIn ys xs).Sublist ys := List.filter_sublist
  have once : (onlyIn xs ys++onlyIn ys xs).Nodup := by
    refine List.nodup_append.mpr ⟨old.sublist sub,new_.sublist sub',?_⟩
    rintro x m _ n rfl
    exact (of_decide_eq_true (List.mem_filter.mp m).2) (sub'.subset n)
  obtain ⟨ok,eq⟩ := installed s (fun _ m => live _ ((sub.append sub').subset m)) once
  obtain ⟨a,ac⟩ := sift_spec xs ys
  obtain ⟨b,bc⟩ := sift_spec ys xs
  simp only [commit,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,a,b,eq]
  refine ⟨ok,?_⟩
  have := sub.length_le
  have := sub'.length_le
  have p := Nat.mul_le_mul_left (4*ys.length+7) small
  have q := Nat.mul_le_mul_right ys.length (show 4*xs.length+7≤107 by omega)
  omega

end Difference

end DCH.Merger.Physical.PaperReplace
