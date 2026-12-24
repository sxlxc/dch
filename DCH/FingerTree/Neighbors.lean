module

public import DCH.FingerTree.MeasuredSplit
import Mathlib.Tactic

/-! Constant-size edits of the double links within a level. Every physical edit
writes a single field at a supplied address. Addresses in the rest of the
level retain both fields. -/

@[expose] public section
namespace DCH.FingerTree.Level
variable {ι : Type*} [DecidableEq ι]

structure Record (ι : Type*) where
  prev : Option ι
  next : Option ι
  deriving DecidableEq

abbrev Heap (ι : Type*) := ι → Record ι

structure Write (ι : Type*) where
  address : ι
  dir : Side
  value : Option ι

def Write.apply (w : Write ι) (heap : Heap ι) : Heap ι :=
  Function.update heap w.address (match w.dir with
    | .left => {heap w.address with prev := w.value}
    | .right => {heap w.address with next := w.value})

def run (ws : List (Write ι)) (heap : Heap ι) := ws.foldl (fun m w => w.apply m) heap

@[simp] theorem run_append (a b : List (Write ι)) (heap : Heap ι) :
    run (a++b) heap = run b (run a heap) := by simp [run]

/-- Write both fields of each node in a bounded new block. -/
def paint (prev next : Option ι) : List ι → List (Write ι)
  | [] => []
  | x::xs => ⟨x,.left,prev⟩ :: ⟨x,.right,xs.head?.or next⟩ :: paint (some x) next xs

omit [DecidableEq ι] in
theorem paint_count (prev next : Option ι) (xs : List ι) : (paint prev next xs).length = 2*xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [paint,ih]; omega

theorem paint_other (xs : List ι) (p q : Option ι) (heap : Heap ι) (y : ι) (hy : y ∉ xs) :
    run (paint p q xs) heap y = heap y := by
  induction xs generalizing p heap with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at hy
    change run (paint (some x) q xs) _ y = _
    rw [ih _ _ hy.2]
    simp [Write.apply,Function.update_of_ne hy.1]

/-- All nodes have exactly their predecessor and successor fields, including
the links to the two exterior addresses. -/
def Segment (heap : Heap ι) (p q : Option ι) : List ι → Prop
  | [] => True
  | x::xs => heap x = ⟨p,xs.head?.or q⟩ ∧ Segment heap (some x) q xs

theorem paint_ok (xs : List ι) (h : xs.Nodup) (p q : Option ι) (heap : Heap ι) :
    Segment (run (paint p q xs) heap) p q xs := by
  induction xs generalizing p heap with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp h
    let m := (Write.apply ⟨x,.right,xs.head?.or q⟩ ((Write.apply ⟨x,.left,p⟩) heap))
    change run (paint (some x) q xs) m x = _ ∧ Segment (run (paint (some x) q xs) m) _ _ _
    refine ⟨?_,ih hd _ _⟩
    rw [paint_other _ _ _ _ _ hx]
    simp [m,Write.apply]

omit [DecidableEq ι] in
theorem Segment.congr {xs : List ι} {m n : Heap ι} {p q}
    (h : Segment m p q xs) (he : ∀ x ∈ xs, n x = m x) : Segment n p q xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨(he x (by simp)).trans h.1,ih h.2 (fun y hy => he y (List.mem_cons_of_mem _ hy))⟩

def edits (p q : Option ι) (block : List ι) : List (Write ι) :=
  (p.map (fun x => Write.mk x .right (block.head?.or q))).toList ++
  (q.map (fun x => Write.mk x .left (block.getLast?.or p))).toList ++ paint p q block

omit [DecidableEq ι] in
theorem edits_bound (p q : Option ι) (xs : List ι) : (edits p q xs).length ≤ 2*xs.length+2 := by
  cases p <;> cases q <;> simp [edits,paint_count]

structure Spliced (old new : Heap ι) (p q : Option ι) (block : List ι) : Prop where
  inside : Segment new p q block
  prev : ∀ a, p = some a → new a = {old a with next := block.head?.or q}
  next : ∀ b, q = some b → new b = {old b with prev := block.getLast?.or p}
  outside : ∀ u, p ≠ some u → q ≠ some u → u ∉ block → new u = old u

theorem splice_ok (heap : Heap ι) (p q : Option ι) (block : List ι) (hn : block.Nodup)
    (hp : ∀ a ∈ p, a ∉ block) (hq : ∀ b ∈ q, b ∉ block)
    (apart : ∀ a ∈ p, ∀ b ∈ q, a ≠ b) :
    Spliced heap (run (edits p q block) heap) p q block := by
  have rb (m : Heap ι) (w : Write ι) (ws : List (Write ι)) :
      run (w::ws) m = run ws (w.apply m) := rfl
  cases p <;> cases q
  all_goals
    simp [edits,rb] at *
    constructor
    · apply paint_ok _ hn
    · rintro a ha
      cases ha
      all_goals
        rw [paint_other _ _ _ _ _ hp]
        simp_all [Write.apply]
    · rintro b hb
      cases hb
      all_goals
        rw [paint_other _ _ _ _ _ hq]
        first | solve | simp_all [Write.apply] | have rev := Ne.symm apart; simp_all [Write.apply,Function.update_of_ne]
    · intro u hu hv hm
      rw [paint_other _ _ _ _ _ hm]
      all_goals simp_all [Write.apply,Function.update_of_ne,Ne.symm]

end DCH.FingerTree.Level
