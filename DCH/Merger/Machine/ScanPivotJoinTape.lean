module

public import DCH.Splitter.ProbeJoinActivation
public import DCH.Merger.Machine.SourceLinks
import Mathlib.Tactic

/-! The current double thread is a linked splitter tape on each contiguous window. The two synthetic endpoint fingers are held in the window header. Moving a real finger reads exactly one source field. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


inductive Ptr where
  | start
  | cell (addr : ℕ)
  | high
  deriving DecidableEq

def pointer (edge : Ptr) (a : Option ℕ) := (a.map Ptr.cell).getD edge

def travel (heap : Storage) (i : ℕ) (field : Fin 9) (stop : Option ℕ) (edge : Ptr) :=
  if stop=some i then edge else
  match FingerTree.Code.read heap i field with
  | some (.ptr x) => Ptr.cell x
  | _ => edge

def tape (heap : Storage) (first last : Option ℕ) : Tape Ptr where
  next
    | .start => pointer .high first
    | .cell i => travel heap i 1 last .high
    | .high => .high
  prev
    | .high => pointer .start last
    | .cell i => travel heap i 8 first .start
    | .start => .start

def row (xs : List ℕ) : ℕ → Ptr
  | 0 => .start
  | i+1 => pointer .high xs[i]?

structure Segment (heap : Storage) (xs : List ℕ) : Prop where
  unique : xs.Nodup
  forward : ∃w,Links heap 1 xs w
  back : ∃w,Links heap 8 xs.reverse w

variable {xs ys zs : List ℕ} {heap : Storage}

theorem middle {a b : Word} (fwd : Links heap 1 (xs++ys++zs) a)
    (rev : Links heap 8 (xs++ys++zs).reverse b)
    (unique : (xs++ys++zs).Nodup) : Segment heap ys := by
  rw [List.reverse_append,List.reverse_append] at rev
  simp only [links_append] at fwd rev
  exact ⟨(List.nodup_append.mp (List.nodup_append.mp unique).1).2.1,
    ⟨_,fwd.1.2⟩,⟨_,rev.2.1⟩⟩

private theorem edge {w : Word} {field : Fin 9}
    (path : Links heap field xs w) {i : ℕ} (le : i+1<xs.length) :
    FingerTree.Code.read heap xs[i] field=some (.ptr xs[i+1]) := by
  induction xs generalizing i with
  | nil => simp at le
  | cons x xs ih =>
    cases i with
    | zero =>
      cases xs with
      | nil => simp at le
      | cons y ys => exact path.1
    | succ i => exact ih path.2 (i:=i) (by simpa using le)

private theorem inner {w : Word} {field : Fin 9}
    (path : Links heap field xs w) (unique : xs.Nodup) {i : ℕ} (le : i+1<xs.length) (a : Ptr) :
    travel heap xs[i] field xs.getLast? a=.cell xs[i+1] := by
  have diff : xs.getLast?≠some xs[i] := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    intro eq
    have := (List.Nodup.getElem_inj_iff unique).mp (Option.some.inj eq)
    omega
  rw [travel,ite_eq_right diff,edge path le]


theorem row_real {i : ℕ} (lt : i<xs.length) : row xs (i+1)=.cell xs[i] := by
  rw [row,List.getElem?_eq_getElem lt]
  rfl

theorem row_final (xs : List ℕ) : row xs (xs.length+1)=.high := by
  rw [row,List.getElem?_eq_none (by omega)]
  rfl

theorem pair {i : ℕ} (s : Segment heap xs) (lt : i+1<xs.length) :
    let t := tape heap xs.head? xs.getLast?
    t.next (row xs (i+1))=row xs (i+1+1) ∧ t.prev (row xs (i+1+1))=row xs (i+1) := by
  rw [row_real lt,row_real (show i<xs.length by omega)]
  obtain ⟨w,a⟩ := s.forward
  obtain ⟨v,b⟩ := s.back
  refine ⟨inner a s.unique lt .high,?_⟩
  have h := inner b (by simpa using s.unique) (i:=xs.length-1-(i+1))
    (by rw [List.length_reverse];omega) .start
  rw [List.getElem_reverse,List.getElem_reverse,List.getLast?_reverse] at h
  change travel heap xs[i+1] 8 xs.head? .start=.cell xs[i]
  simpa only [show xs.length-1-(xs.length-1-(i+1))=i+1 by omega,
    show xs.length-1-(xs.length-1-(i+1)+1)=i by omega] using h

theorem maps (s : Segment heap xs) : (tape heap xs.head? xs.getLast?).Maps xs.length (row xs) := by
  intro i hi
  rcases eq_or_ne xs [] with rfl|live
  · obtain rfl : i=0 := by simp at hi;exact hi
    exact ⟨rfl,rfl⟩
  rcases i with _|i
  · cases xs with
    | nil => contradiction
    | cons x rest =>
      refine ⟨rfl,?_⟩
      change travel heap x 8 (some x) .start=.start
      rw [travel,ite_eq_left rfl]
  rcases hi.lt_or_eq with lt|eq
  · exact pair s lt
  · rw [show i=xs.length-1 by omega,Nat.sub_add_cancel (show 1≤xs.length by omega),row_final,
      show xs.length=xs.length-1+1 by omega]
    have last := row_real (xs:=xs) (i:=xs.length-1) (by omega)
    rw [last,List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    refine ⟨?_,rfl⟩
    change travel heap _ 1 (some _) .high=.high
    rw [travel,ite_eq_left rfl]

end DCH.Merger.Physical.PaperReplace.Direct.Junction
