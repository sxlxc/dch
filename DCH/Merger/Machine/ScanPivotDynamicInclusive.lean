module

public import DCH.Merger.Machine.ScanPivotDynamicRange
import Mathlib.Tactic

/-! The inclusive split compares the immediate predecessor for equality using one reverse link. Its result starts exactly the segment collected into the next reverse splitter. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

variable {table : CandidateTable S} {i j n : ℕ} {col : ℝ} {a : ColumnArray (UpperChain S)}

def EqualAt (heap : Storage) (x : ℝ) (p : Ptr) :=
  accept_ heap true x p ∧ ¬accept_ heap false x p

def first_ (heap : Storage) (t : Tape Ptr) (x : ℝ) (p : Ptr) :=
  if EqualAt heap x (t.prev p) then t.prev p else p

theorem first_inclusive (mem : Memory heap loc table xs) (a : ColumnArray (UpperChain S)) (x : ℝ) :
    first_ heap (source heap xs) x (row xs (a.index x+1)) =
      row xs (CandidateTable.firstInclusive a (a.index x) x+1) := by
  have end_ := (a.index_bounds x).2.trans (bound_index mem a)
  have prev := (maps mem.segment _ end_).2
  rw [first_,source,prev,CandidateTable.firstInclusive]
  generalize a.index x=j at end_ ⊢
  cases j with
  | zero => simp [EqualAt,row,accept_]
  | succ j =>
    have bound : j<table.data.size := by rw [←count mem];exact end_
    have points : a.points.size=xs.length := by
      rw [a.points_eq,List.size_toArray,count mem,table.size]
    have ok : 0<j+1 ∧ j+1≤a.points.size := ⟨by omega,by omega⟩
    have test : EqualAt heap x (row xs (j+1)) ↔ (a.points[j]'(by omega)).1=x := by
      rw [EqualAt,compare mem bound,compare mem bound,table.point]
      simp only [a.points_eq,List.getElem_toArray,EqualityIndex.Pivot.Shared.Incremental.passes]
      change (_≤_ ∧ ¬ _<_) ↔ _
      rw [not_lt,le_antisymm_iff]
    rw [dite_eq_left ok,test]
    simp only [Nat.add_sub_cancel]
    split <;> rfl

theorem end_same (a : ColumnArray (UpperChain S)) (x : ℝ) : (a.right x).keys.past=a.keys.past := by
  change a.keys.first+(a.keys.past-a.keys.first)=_
  exact Nat.add_sub_of_le a.keys.ordered

structure Gather (heap : Storage) (t : Tape Ptr) (end_ : Ptr) (x y : ℝ)
    (start_ out : Ptr) (chunk : List ℕ) (k : ℕ) : Prop where
  steps : ∃mid i j,Walk heap t end_ x start_ mid i ∧ Walk heap t end_ y mid out j ∧
    Collect t out (first_ heap t x mid) (chunk.map Ptr.cell) ∧ k=i+j+3+setupFee chunk

open TreeSplitter
theorem gather (mem : Memory heap loc table xs) (a : ColumnArray (UpperChain S)) (x y : Point) :
    let part := table.interval a x y
    let chunk := segmentOf xs part.handle
    ∃k,Gather heap (source heap xs) (row xs (a.keys.past+1)) x.1 y.1 (row xs (a.keys.first+1))
      (row xs (part.rest.keys.first+1)) chunk k ∧
      k+Dynamic.bank (startIndex chunk)+10*part.rest.keys.size≤10*a.keys.size+18 := by
  let part := table.interval a x y
  let chunk := segmentOf xs part.handle
  obtain ⟨i,first,low⟩ := walk mem a x.1
  obtain ⟨j,last,high⟩ := walk mem (a.right x.1) y.1
  rw [end_same] at last
  have win : Window heap loc part.handle chunk := mem.slice rfl
  refine ⟨_,⟨⟨_,_,_,first,last,?_,rfl⟩⟩,?_⟩
  · rw [first_inclusive mem]
    exact collect mem part.handle.order (by rw [count mem];exact part.handle.bound)
  · obtain ⟨_,paid⟩ := build_spec (chunk.map Ptr.cell)
    rw [List.length_map] at paid
    have len := win.length
    have size : part.handle.size+part.rest.keys.size≤a.keys.size+1 := table.interval_size a x y
    change j+3*part.rest.keys.size≤_ at high
    change i+j+3+setupFee chunk+Dynamic.bank (startIndex chunk)+10*part.rest.keys.size≤_
    unfold setupFee startIndex
    omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
