module

public import DCH.Queries.Machine.Charts
public import DCH.Machine.Call
public import DCH.Hull
import Mathlib.Tactic

/-! The query kernel receives a homogeneous time or the two original
coordinates of a line. Its reply is either nil or a point in that chart.
Only the chart's saved data are persistent across the controller's calls. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical
open PointerMachine IntervalTree Envelope

def publicProgram (P : Routine (9+K) F) : HullProgram :=
  ⟨P.machine,P.first,⟨Fin.castAdd K,Fin.castAdd_injective ..⟩⟩

def Output (s : Memory K F) (a : Answer) : Prop :=
  s.reg (port 0)=.scalar (HullProgram.answerFields a).1 ∧
  ∀ i (h : i < (HullProgram.answerFields a).2.length),
    let p := (HullProgram.answerFields a).2[i]
    have hi := lt_of_lt_of_le h (HullProgram.answerFields_length a)
    s.reg (port ⟨2*i+1,by omega⟩)=.scalar p.1 ∧ s.reg (port ⟨2*i+2,by omega⟩)=.scalar p.2

theorem output_iff (P : Routine (9+K) F) (s : P.machine.State) (a : Answer) :
    (publicProgram P).returns s a ↔ Output (P.memory s) a := Iff.rfl

theorem output_empty {s : Memory K F} (tag : s.reg (port 0)=.scalar 1) : Output s .empty :=
  ⟨by simpa [HullProgram.answerFields] using tag,fun _ h => by simp [HullProgram.answerFields] at h⟩

theorem output_extreme {s : Memory K F} {p : Point} (tag : s.reg (port 0)=.scalar 2) (xy : Argument s p) :
    Output s (.extreme p) := by
  refine ⟨tag,fun i h => ?_⟩
  have zero : i=0 := by simpa [HullProgram.answerFields] using h
  subst i
  exact xy

def PointReply (s : Memory K F) : Option Point → Prop
  | none => s.reg (port 0)=.nil
  | some p => s.reg (port 0)=.scalar 0 ∧ Argument s p

structure Kernel (K F : ℕ) where
  vertical : Frame → Bool → Routine (9+K) F
  contact : Frame → Bool → Routine (9+K) F

/-- The kernel may use private storage during a query. Every call
preserves the given representation, including its abstract cost state. -/
structure VerticalSpec (P : Kernel K F) (I : Store K F → Prop) (S : Finset Point) (time space : ℕ) : Prop where
  query : ∀ k rev s x, I (saved s) → SlopeArg s x →
    ∃ u a, (P.vertical k rev).Runs s u time space ∧ I (saved u) ∧
      DirectionalAnswer (chartSet S k rev) x a ∧ PointReply u a

structure ContactSpec (P : Kernel K F) (I : Store K F → Prop) (S : Finset Point) (time space : ℕ) : Prop where
  query : ∀ k rev s q, I (saved s) → Argument s q →
    ∃ u a, (P.contact k rev).Runs s u time space ∧ I (saved u) ∧ PointReply u a ∧
      ((activity (chartSet S k rev) q).Nonempty → BoundAnswer (chartSet S k rev) q a)

theorem saved_size {s t : Memory K F} (same : saved t=saved s) : t.size=s.size :=
  congrArg (fun u : Store K F => u.heap.keys.card) same

def load (r : Fin 9) (w : ℝ) (s : Memory K F) := s.put (port r) (.scalar w)

theorem saved_load (r : Fin 9) (w : ℝ) (s : Memory K F) : saved (load r w s)=saved s := by
  simp only [load,Store.put,saved,Store.mk.injEq,and_true]
  funext j
  have ne : Fin.natAdd 9 j ≠ port (K:=K) r := fun e => by have := congrArg Fin.val e; simp [port] at this; omega
  simp [Store.extra,Function.update_of_ne ne]

def setConstant (r : Fin 9) (x : ℝ) (K F : ℕ) : Routine (9+K) F := (Assignment.constant x (port r)).routine F

theorem setConstant_runs (r : Fin 9) (x : ℝ) (s : Memory K F) :
    (setConstant r x K F).Runs s (load r x s) 1 s.size := Assignment.runs rfl

end DCH.Primal.Physical
