module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.BandFold
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveOrder
open DCH.Merger Historical Overlay Fusion
open scoped Classical

variable {S T U V : Finset Point} {H D : Finset Shortcut}
local notation "B" => SiteBand S T H
local notation "E" => EdgeEquality S T H

inductive Write (S T : Finset Point) (H : Finset Shortcut)
  | push (band : SiteBand S T H)
  | defer (e : EdgeEquality S T H) (x : ℝ)
  | commit

local notation "Op" => Write S T H

/-- A second deferred suffix, or a commit without an outstanding suffix,
is invalid. The head of the list is the next row read by the coalescer. -/
def execute : List Op → Option B → List B → Option (Option B × List B)
  | [], slot, stack => some (slot,stack)
  | .push b :: ops, slot, stack => execute ops slot (b::stack)
  | .defer e x :: ops, none, stack => execute ops (some (.reversed (.equality e) (.cut x))) stack
  | .commit :: ops, some b, stack => execute ops none (b::stack)
  | _, _, _ => none

def writes (ops : List Op) := ops.countP fun op => match op with
  | .commit => false
  | _ => true

def allowed : Op → Bool
  | .push (.reversed (.equality _) (.cut _)) => false
  | _ => true

def Ordered (bands : List B) (busy : ℕ) :=
  ∃ ops : List Op, ops.all allowed ∧ writes ops = bands.length ∧ ∀ slot stack, (busy ≠ 0 → slot = none) →
    execute ops slot stack = some (slot,bands.reverse ++ stack)

variable {bs cs : List (SiteBand S T H)} {m : ℕ}

theorem execute_append {ops more : List Op} {slot slot' : Option B} {stack stack' : List B}
    (h : execute ops slot stack = some (slot',stack')) :
    execute (ops ++ more) slot stack = execute more slot' stack' := by
  induction ops generalizing slot stack with
  | nil => simp [execute] at h;obtain ⟨rfl,rfl⟩ := h;rfl
  | cons op ops ih =>
    cases op <;> cases slot <;> simp only [List.cons_append,execute] at h ⊢ <;>
      first | contradiction | exact ih h

theorem direct (bs : List B) (m : ℕ) (ok : ∀ b ∈ bs, allowed (.push b)) : Ordered bs m := by
  refine ⟨bs.map Write.push,by simpa [List.all_eq_true] using ok,?_,?_⟩
  · induction bs with
    | nil => rfl
    | cons b bs ih => simp [writes] at ih ⊢
  intro slot stack _
  clear ok
  induction bs generalizing stack with
  | nil => rfl
  | cons b bs ih => simp [execute,ih]

theorem Ordered.prefix (h : Ordered bs m) (x : ℝ) (e : E) :
    Ordered (.reversed (.cut x) (.equality e)::bs) m := by
  obtain ⟨ops,legal,len,run⟩ := h
  refine ⟨.push (.reversed (.cut x) (.equality e)) :: ops,by simp [allowed,legal],?_,?_⟩
  · simp [writes] at len ⊢;omega
  intro slot stack free
  simpa [execute] using run slot (.reversed (.cut x) (.equality e)::stack) free

theorem Ordered.suffix (h : Ordered bs 0) (e : E) (x : ℝ) :
    Ordered (bs ++ [SiteBand.reversed (.equality e) (.cut x)]) 1 := by
  obtain ⟨ops,legal,len,run⟩ := h
  refine ⟨.defer e x :: (ops ++ [.commit]),by simp [allowed,legal],?_,?_⟩
  · simp [writes,List.countP_append] at len ⊢;omega
  intro slot stack free
  rw [free (by decide),execute,execute_append (run _ _ (by simp))]
  simp [execute]

theorem Ordered.append (h : Ordered bs m) (g : Ordered cs 1) : Ordered (bs ++ cs) 1 := by
  obtain ⟨o,u,l,r⟩ := h
  obtain ⟨p,v,k,s⟩ := g
  refine ⟨o ++ p,by simp [u,v],by simp [writes,List.countP_append] at l k ⊢;omega,?_⟩
  intro slot stack free
  rw [free (by decide),execute_append (r none stack (fun _ => rfl)),s _ _ (fun _ => rfl)]
  simp

theorem initial {W : EdgeWindows S U} {read p q s}
    (run : InitialRun W read p q s bs) : Ordered bs q.inversions := by
  induction run with
  | collapsed | repair | allLeft | allRight => apply direct; simp [allowed]
  | «prefix» _ _ _ _ _ _ _ ih => exact ih.prefix _ _
  | «suffix» _ _ _ _ _ _ _ ih => exact ih.suffix _ _

theorem payload {W : EdgeWindows S U} {p q s}
    (run : PayloadInitial W p q s bs) : Ordered bs q.inversions := by
  induction run with
  | collapsed | repair | allLeft | allRight => apply direct; simp [allowed]
  | «prefix» _ _ _ _ _ _ _ ih => exact ih.prefix _ _
  | «suffix» _ _ _ _ _ _ _ ih => exact ih.suffix _ _

end DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveOrder
