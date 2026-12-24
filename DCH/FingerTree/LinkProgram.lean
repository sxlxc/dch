module

public import DCH.FingerTree.WholeLevel
import Mathlib.Tactic

/-! Relocate read/write/branch programs into a common controller. The
relocation preserves each actual primitive step. A halt at the end of an
embedded segment may be replaced by the next outer control block. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code.Flow
open PointerMachine
variable {L K : Type}

def relocate (map : L → K) : Instruction (Fin 10) (Fin 9) L → Instruction (Fin 10) (Fin 9) K
  | .halt => .halt
  | .clear d n => .clear d (map n)
  | .constant v d n => .constant v d (map n)
  | .copy a d n => .copy a d (map n)
  | .arithmetic op x y d n => .arithmetic op x y d (map n)
  | .equal x y yes no => .equal x y (map yes) (map no)
  | .less x y yes no => .less x y (map yes) (map no)
  | .alloc d n => .alloc d (map n)
  | .release d n => .release d (map n)
  | .read a f d n => .read a f d (map n)
  | .write a f d n => .write a f d (map n)

variable {A B : Type} [Fintype A] [Fintype B]
    (old : A → Block A) (big : B → Block B)
    (map : Label old → Label big)

def route (s : (machine old).State) : (machine big).State := ⟨map s.pc,s.reg,s.heap⟩

theorem simulateStep (printed : ∀ i, instruction old i ≠ .halt →
    instruction big (map i) = relocate map (instruction old i)) {s t : (machine old).State}
    (h : (machine old).step s = some t) : (machine big).step (route old big map s) = some (route old big map t) := by
  obtain ⟨pc,reg,heap⟩ := s
  cases he : instruction old pc with
  | halt => simp [step,machine,withCode,he] at h
  | clear d n | constant _ d n | copy _ d n | alloc d n =>
    have eq := printed pc (by rw [he]; intro h; contradiction)
    simp [step,machine,withCode,he] at h
    subst t
    simp [step,machine,withCode,route,eq,he,relocate,State.fresh]
  | equal a b y n =>
    have eq := printed pc (by rw [he]; intro h; contradiction)
    simp [step,machine,withCode,he] at h
    subst t
    by_cases cmp : reg a = reg b <;> simp [step,machine,withCode,route,eq,he,relocate,cmp]
  | arithmetic op a b d n | less a b d n =>
    have eq := printed pc (by rw [he]; intro h; contradiction)
    cases ha : reg a <;> simp [step,machine,withCode,he,ha] at h
    cases hb : reg b <;> simp [hb] at h
    subst t
    simp [step,machine,withCode,route,eq,he,relocate,ha,hb]
    all_goals split <;> rfl
  | release d n =>
    have eq := printed pc (by rw [he]; intro h; contradiction)
    cases ha : reg d <;> simp [step,machine,withCode,he,ha] at h
    rename_i a
    by_cases live : a ∈ heap <;> simp [live] at h
    subst t
    simp [step,machine,withCode,route,eq,he,relocate,ha,live]
  | read a f d n | write a f d n =>
    have eq := printed pc (by rw [he]; intro h; contradiction)
    cases ha : reg a <;> simp [step,machine,withCode,he,ha] at h
    rename_i p
    cases hm : heap.lookup p <;> simp [hm] at h
    subst t
    simp [step,machine,withCode,route,eq,he,relocate,ha,hm]

theorem simulate (printed : ∀ i, instruction old i ≠ .halt →
    instruction big (map i) = relocate map (instruction old i)) {s t : (machine old).State} {k p : ℕ}
    (trace : Trace (machine old) s t k p) :
    Trace (machine big) (route old big map s) (route old big map t) k p := by
  induction trace with
  | refl => exact Trace.refl _
  | step h _ ih => exact Trace.step (simulateStep old big map printed h) ih
  | weaken _ ht hp ih => exact ih.weaken ht hp

/-- The embedded block has the same operations as the original. Its terminal
branch may be replaced when it previously halted. -/
structure Link (old : A → Block A) (big : B → Block B) where
  stage : A → B
  ops : ∀ b, (big (stage b)).ops = (old b).ops
  jump : ∀ b, match (old b).jump with
    | .stop => True
    | .go s => (big (stage b)).jump = .go (stage s)
    | .equal x y s t => (big (stage b)).jump = .equal x y (stage s) (stage t)
    | .less x y s t => (big (stage b)).jump = .less x y (stage s) (stage t)

variable {old big}

def Link.loc (e : Link old big) (p : Pos old) : Label big :=
  label big (e.stage p.1) ⟨p.2.val,by rw [e.ops]; exact p.2.isLt⟩

def Link.pc (e : Link old big) (i : Label old) : Label big :=
  e.loc ((Fintype.equivFin (Pos old)).symm i)

theorem Link.position (e : Link old big) (b : A) (i : Fin ((old b).ops.length+1)) :
    e.pc (label old b i) = label big (e.stage b) ⟨i.val,by rw [e.ops]; exact i.isLt⟩ := by
  unfold pc label
  rw [Equiv.symm_apply_apply]
  rfl

theorem Link.entry (e : Link old big) (b : A) : e.pc (Flow.entry old b) = Flow.entry big (e.stage b) :=
  e.position b 0

theorem Link.instructions (e : Link old big) (pc : Label old) (active : instruction old pc ≠ .halt) :
    instruction big (e.pc pc) = relocate e.pc (instruction old pc) := by
  obtain ⟨⟨b,i⟩,rfl⟩ := (Fintype.equivFin (Pos old)).surjective pc
  change instruction big (e.pc (label old b i)) = relocate e.pc (instruction old (label old b i))
  rw [e.position,printed,printed]
  by_cases run : i.val < (old b).ops.length
  · have r : i.val < (big (e.stage b)).ops.length := by rw [e.ops]; exact run
    simp only [codeAt,dite_eq_left r,dite_eq_left run]
    have idx : (big (e.stage b)).ops[i.val] = (old b).ops[i.val] := by simp [e.ops]
    rw [idx]
    have relocateOp {K L : Type} (op : Op) (m : K → L) (k : K) :
        relocate m (op.instr k) = op.instr (m k) := by cases op <;> rfl
    rw [relocateOp,e.position]
  · have r : ¬ i.val < (big (e.stage b)).ops.length := by rw [e.ops]; exact run
    simp only [codeAt,dite_eq_right r,dite_eq_right run]
    have branches := e.jump b
    cases h : (old b).jump with
    | stop =>
      change instruction old (label old b i) ≠ .halt at active
      rw [printed] at active
      simp [codeAt,run,h,Jump.instr] at active
    | go n => rw [h] at branches; simp [branches,Jump.instr,relocate,e.entry]
    | equal x y s t | less x y s t => rw [h] at branches; simp [branches,Jump.instr,relocate,e.entry]

theorem Link.trace (e : Link old big) {b c : A} {m n : Memory} {k p : ℕ}
    (run : Trace (machine old) (state old (Flow.entry old b) m) (state old (Flow.entry old c) n) k p) :
    Trace (machine big) (state big (Flow.entry big (e.stage b)) m) (state big (Flow.entry big (e.stage c)) n) k p := by
  have h := simulate old big e.pc e.instructions run
  simpa [route,state,e.entry] using h

end DCH.FingerTree.Code.Flow
