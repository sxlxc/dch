module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamWalk
import Mathlib.Tactic

/-! Relate the two physical edge fingers carried through site classification to the first vertex of the corresponding ray scan. A rightward scan may need one extra predecessor on an exact column. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}
variable {X : Finset Point} {row : SiteInput X} {node i j : ℕ}
variable {L : List Point} {loc : Point→ℕ} {idx : ℕ} {cur : EdgeCursor L} {h : Storage}
variable {dir : Bool}
variable {lo hi : ℝ} {arr : AlignedArray L lo hi}

def column (lo hi : ℝ) (dir : Bool) := if dir then lo else hi

theorem inner_index {s : ColumnArray L} (hit : s.Valid x) (inside : InnerSpan L x) :
    0<s.index x ∧ s.index x<L.length := by
  obtain ⟨⟨p,m,left⟩,q,n,right⟩ := inside
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp n
  have lt := (s.before_after hit _ hi).mp left.le
  have stop := mt (s.before_after hit _ hj).mpr right.not_ge
  omega

theorem inner_near {s : ColumnArray L} (hit : s.Valid x) (inside : InnerSpan L x)
    (lt : s.index x-1<L.length) (eq : L[s.index x-1].1=x) : 0<s.index x-1 := by
  obtain ⟨p,m,left⟩ := inside.1
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  have before := (s.before_after hit _ hi).mp left.le
  exact Nat.lt_of_le_of_lt (Nat.zero_le i) (lt_of_le_of_ne (by omega) (by
    intro same
    exact left.ne (by simpa only [same] using eq)))

theorem finger {j : ℕ} {prev next : Word} (cut : AtRank L loc j prev next) (pos : 0<j)
    (lt : j-1<L.length) : prev=.ptr (loc L[j-1]) := by
  obtain ⟨P,Q,shape,rank,eq,_⟩ := cut
  have take : L.take j=P := by rw [shape,←rank,List.take_left]
  rw [eq,←take]
  cases j with
  | zero => contradiction
  | succ i =>
    simp only [Nat.succ_sub_one] at lt ⊢
    rw [List.take_succ_eq_append_getElem lt,List.getLast?_append]
    simp [name]

theorem leftmost (ordered : L.Pairwise fun a b => a.1<b.1)
    (inside : InnerSpan L (column lo hi dir))
    (_positive : 0<(arr.cursor (!dir)).size) :
    let j := arr.store.index (column lo hi dir)
    let n := (arr.cursor (!dir)).position 0
    ∃lt : j-1<L.length,
      n=if dir ∧ L[j-1].1=column lo hi dir then j-2 else j-1 := by
  have l := arr.valid _ ⟨le_rfl,arr.width⟩
  have h := arr.valid _ ⟨arr.width,le_rfl⟩
  have exact_ := arr.range.unique (arr.store.range ordered lo hi arr.width l h)
  cases dir
  · have bounds := inner_index h (by simpa [column] using inside)
    refine ⟨by simp [column];omega,?_⟩
    simp [column,AlignedArray.cursor,EdgeCursor.ofRange,EdgeCursor.position,exact_,ColumnArray.range]
  have bounds := inner_index l (by simpa [column] using inside)
  refine ⟨by simp [column];omega,?_⟩
  simp only [column,AlignedArray.cursor,EdgeCursor.ofRange,EdgeCursor.position,exact_,ColumnArray.range,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,Nat.add_zero,true_and,ColumnArray.firstEdge,bounds.1,bounds.2.le,
    and_self,↓reduceDIte,ColumnArray.point_eq,bounds.2.ne]

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
