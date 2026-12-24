module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverPreserve
import Mathlib.Tactic

/-! Construct the ordinary search tower directly by following the physical source window between its two header pointers. -/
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

/-- Start and stop are supplied by the window header. Each nonempty
step compares them, reads the link when needed and pushes the saved
item on the front of the tower returned by the suffix. The penultimate index is the scalar returned
with the root. Charge a unit for initializing the count and one per
increment, including the last row. -/
inductive Feed (h : Storage) : Option ℕ → Option ℕ → Tower Ptr 0 → ℝ → ℕ → Prop
  | empty : Feed h none none .empty 0 3
  | last (i : ℕ) :
      Feed h (some i) (some i) (push false (leaf (.cell i)) .empty).1 1
        ((push false (leaf (Ptr.cell i)) .empty).2+10+2)
  | next {i j stop t n : _} {count : ℝ} (ne : i≠stop)
      (link : read h i 1=some (.ptr j)) (tail : Feed h (some j) (some stop) t count n) :
      Feed h (some i) (some stop) (push false (leaf (.cell i)) t).1 (count+1)
        ((push false (leaf (.cell i)) t).2+n+8+1)

def growTower (xs : List ℕ) :=
  Dynamic.many false ((xs.map Ptr.cell).map Dynamic.leaf) .empty

theorem feed_all {f : Word} (path : Links h 1 xs f) (nodup : xs.Nodup) :
    Feed h xs.head? xs.getLast? (growTower xs).1 xs.length ((growTower xs).2+8*xs.length+2) := by
  induction xs with
  | nil =>
    rw [List.length_nil,Nat.cast_zero]
    exact .empty
  | cons i xs ih =>
    cases xs with
    | nil =>
      rw [List.length_singleton,Nat.cast_one]
      exact .last i
    | cons j ys =>
      obtain ⟨absent,rest⟩ := List.nodup_cons.mp nodup
      have shorter := ih path.2 rest
      have exists_ : ∃z,(j::ys).getLast?=some z := ⟨_,List.getLast?_eq_some_getLast (by simp)⟩
      obtain ⟨z,end_⟩ := exists_
      rw [end_] at shorter
      have ne : i≠z := fun eq => absent (eq ▸ List.mem_of_getLast? end_)
      have step := Feed.next ne (j:=j) path.1 shorter
      simp only [List.getLast?_cons_cons,end_,List.head?_cons]
      rw [List.length_cons,Nat.cast_succ]
      let t := growTower (j::ys)
      change Feed h (some i) (some z) (push false (leaf (.cell i)) t.1).1 (↑(j::ys).length+1)
        ((push false (leaf (.cell i)) t.1).2+t.2+1+8*(j::ys).length.succ+2)
      convert step using 1
      dsimp [t]
      omega

theorem feed_bound (xs : List ℕ) :
    Dynamic.items (growTower xs).1=xs.map Ptr.cell ∧
    (growTower xs).2+8*xs.length+2+Dynamic.bank (growTower xs).1≤12*xs.length+3 := by
  obtain ⟨eq,bill⟩ := Dynamic.build_spec (xs.map Ptr.cell)
  change (growTower xs).2+(xs.map Ptr.cell).length+1+Dynamic.bank (growTower xs).1≤_ at bill
  rw [List.length_map] at bill
  exact ⟨eq,by omega⟩

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
