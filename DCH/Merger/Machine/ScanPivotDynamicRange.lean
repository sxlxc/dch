module

public import DCH.Merger.Machine.ScanPivotDynamicFront
import Mathlib.Tactic

/-! A forward cursor bounded by a supplied end pointer implements the two packet splits of CandidateTable.interval. This costs one linear sweep across all reverse blocks. No absolute rank is supplied to the walk. -/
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

theorem row_ne (mem : Memory heap loc table xs) (lt : i<j) (hi : j≤xs.length) :
    row xs (i+1)≠row xs (j+1) := by
  have ei := lt.trans_le hi
  rw [row_real ei]
  rcases hi.lt_or_eq with le|eq
  · rw [row_real le]
    intro same
    exact lt.ne ((List.Nodup.getElem_inj_iff mem.segment.unique).mp (Ptr.cell.inj same))
  · rw [eq,row_final]
    simp

theorem bound_index (mem : Memory heap loc table xs) (a : ColumnArray (UpperChain S)) :
    a.keys.past≤xs.length := by
  have h := a.keys.bounded
  rw [count mem,table.size]
  simpa only [a.keys_eq,List.size_toArray,List.length_map] using h

theorem accepts (mem : Memory heap loc table xs)
    (lo : a.keys.first≤ i) (hi : i<a.keys.past) :
    accept_ heap true col (row xs (i+1)) ↔ i<a.index col := by
  have bound : i<table.data.size := by rw [←count mem];exact hi.trans_le (bound_index mem a)
  rw [compare mem bound,table.point]
  have indexSize : i-a.keys.first<a.keys.size := by unfold SplitArraySpec.size;omega
  have sz : i<a.keys.data.size := hi.trans_le a.keys.bounded
  have hit := a.keys.key_spec col (i-a.keys.first+1)
  simp only [SplitArraySpec.key,Nat.add_one_ne_zero,ite_false,Nat.add_one_sub_one,indexSize,
    ↓reduceDIte,SplitArraySpec.get] at hit
  simp only [show a.keys.first+(i-a.keys.first)=i by omega,a.key_eq i sz,decide_eq_true_eq] at hit
  change _≤_ ↔ _
  rw [hit,ColumnArray.index,(a.keys.search_spec col).1]
  omega

inductive Walk (heap : Storage) (t : Tape Ptr) (end_ : Ptr) (col : ℝ) : Ptr → Ptr → ℕ → Prop
  | endAt : Walk heap t end_ col end_ end_ 1
  | done {p : Ptr} (no : ¬accept_ heap true col p) : Walk heap t end_ col p p 2
  | more {p q : Ptr} {k : ℕ} (live : p≠end_) (ok : accept_ heap true col p)
      (rest : Walk heap t end_ col (t.next p) q k) : Walk heap t end_ col p q (k+3)

theorem sweepTo {i : ℕ} (mem : Memory heap loc table xs) (lo : a.keys.first≤ i) (hi : i≤a.index col) :
    ∃k,Walk heap (source heap xs) (row xs (a.keys.past+1)) col (row xs (i+1)) (row xs (a.index col+1)) k ∧
      k+3*i≤3*a.index col+2 := by
  have upper := (a.index_bounds col).2
  rcases hi.lt_or_eq with lt|rfl
  · have inside := lt.trans_le upper
    obtain ⟨k,run,fee⟩ := sweepTo mem (Nat.le_succ_of_le lo) lt
    have edge := (maps mem.segment _ (inside.trans_le (bound_index mem a))).1
    rw [←edge] at run
    exact ⟨_,.more (row_ne mem inside (bound_index mem a)) ((accepts mem lo inside).mpr lt) run,by omega⟩
  · rcases upper.lt_or_eq with lt|eq
    · exact ⟨_,.done (mt (accepts mem lo lt).mp (lt_irrefl _)),by omega⟩
    · rw [eq]
      exact ⟨_,.endAt,by omega⟩
termination_by a.index col-i
decreasing_by omega

theorem walk (mem : Memory heap loc table xs) (a : ColumnArray (UpperChain S)) (x : ℝ) :
    ∃k,Walk heap (source heap xs) (row xs (a.keys.past+1)) x
      (row xs (a.keys.first+1)) (row xs (a.index x+1)) k ∧
      k+3*(a.right x).keys.size≤3*a.keys.size+2 := by
  obtain ⟨k,run,fee⟩ := sweepTo mem le_rfl (a.index_bounds x).1
  have upper := (a.index_bounds x).2
  have past : (a.right x).keys.past=a.keys.past := by
    change a.keys.first+(a.keys.past-a.keys.first)=_
    exact Nat.add_sub_of_le a.keys.ordered
  refine ⟨_,run,?_⟩
  rw [SplitArraySpec.size,past,SplitArraySpec.size]
  change k+3*(a.keys.past-a.index x)≤_
  omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
