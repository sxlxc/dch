module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowCall
public import DCH.Merger.ClippedOwnerFinger
import Mathlib.Tactic

/-! Read a hidden run from its two cutting incidences and one source successor. The full run is used only in the representation proof. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ShortcutRuns
open ShortcutGuardScan (Ordered Increasing CutHits)
variable {l mid r old : List CutGuard} {g : CutGuard} {xs : List Point} {blocks : List Block}

/-- The two cutting records find the first and last input in their
closed extent. Reading one forward link gives the second input if any. -/
structure Links where
  first : Option Point
  second : Option Point
  last : Option Point

def Links.samples (q : Links) : List Point :=
  match q.first,q.second,q.last with
  | none,_,_ => []
  | some x,none,_ => [x]
  | some x,some y,none => [x,y]
  | some x,some y,some z => if y.1<z.1 then [x,y,z] else [x,y]

def Links.Rep (q : Links) (xs : List Point) : Prop :=
  q.first=xs.head? ∧ q.second=xs.tail.head? ∧ q.last=xs.getLast?

theorem Links.correct {q : Links} (valid : q.Rep xs) (ord : xs.Pairwise (fun p q => p.1<q.1)) :
    q.samples=compress xs := by
  obtain ⟨a,b,c⟩ := valid
  simp only [samples,a,b,c]
  match xs with
  | [] | [_] | [_,_] => simp [compress]
  | x::y::z::zs =>
    have lt := (List.pairwise_cons.mp ord.tail).1 _ (List.getLast_mem (by simp))
    rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_cons_of_ne_nil (by simp),
      List.getLast?_eq_some_getLast (by simp)]
    simp [compress,lt]

def run (T : Finset Point) (g : CutGuard) :=
  (UpperChain T).filter fun p => decide (CutHits g p)

theorem in_run {p : Point} : p∈run T g ↔ p∈upperVertices T ∧ CutHits g p := by
  simp [run,mem_upperChain]

theorem sorted_run (T : Finset Point) (g : CutGuard) : (run T g).Pairwise (fun p q => p.1<q.1) :=
  (upperChain_increasing T).filter _

def JumpTable (T : Finset Point) (old : List CutGuard) (read : CutGuard → Links) :=
  ∀g∈old,(read g).Rep (run T g)

def jump (read : CutGuard → Links) (g : CutGuard) : TimeM ℕ Block := do
  TimeM.tick 21
  pure ⟨(read g).samples,some g⟩

theorem jump_correct {read : CutGuard → Links} (table : JumpTable T old read) (m : g∈old) :
    (jump read g).ret=⟨compress (run T g),some g⟩ ∧ (jump read g).time=21 := by
  simp [jump,Links.correct (table g m) (sorted_run T g)]

def single (p : Point) : Block := ⟨[p],none⟩

theorem Fits.prepend {parts : List (List Point)} (fit : Fits old blocks parts) (xs : List Point) :
    Fits old (xs.map single++blocks) (xs.map (fun p => [p])++parts) := by
  induction xs with
  | nil => exact fit
  | cons x xs ih => exact Fits.vertex ih

theorem self_data (xs : List Point) (parts : List (List Point)) :
    data (xs.map (fun p => [p])++parts)=xs++data parts := by
  induction xs <;> simp_all [data]

end ShortcutRuns

end DCH.Merger
