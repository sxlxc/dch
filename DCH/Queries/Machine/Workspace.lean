module

public import DCH.Queries.Machine.Interface
public import DCH.Machine.Expression
import Mathlib.Tactic

/-! Arithmetic workspace for compiling the finite public query controller.
Each expression is evaluated by actual scalar instructions. Callees cannot
access the saved point coordinates and expression temporaries. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.Workspace
open PointerMachine

abbrev Registers (K V T : ℕ) := (9+K)+(V+(T+1))
abbrev Mem (K V T F : ℕ) := Store (Registers K V T) F
abbrev Scalar (V : ℕ) := Expr (Fin V)

def baseReg (j : Fin (9+K)) : Fin (Registers K V T) := Fin.castAdd _ j
def io (j : Fin 9) : Fin (Registers K V T) := baseReg (port j)
def slot (i : Fin V) : Fin (Registers K V T) := Fin.natAdd _ (Fin.castAdd _ i)
def scratch (j : ℕ) : Fin (Registers K V T) :=
  Fin.natAdd _ (Fin.natAdd V (Fin.ofNat (T+1) j))

def Typed (m : Mem K V T F) (v : Fin V → ℝ) : Prop :=
  ∀ j, m.reg (slot j)=.scalar (v j)

private theorem banks {K V T : ℕ} (i : Fin V) (j : ℕ) : slot (K:=K) (T:=T) i ≠ scratch j := by
  intro eq
  have h := congrArg Fin.val eq
  simp [slot,scratch] at h
  omega

private theorem leftScratch (j : Fin (9+K)) (i : ℕ) : baseReg (V:=V) (T:=T) j ≠ scratch i := by
  intro eq
  have h := congrArg Fin.val eq
  simp [baseReg,scratch] at h
  omega

theorem leftSlot (j : Fin (9+K)) (i : Fin V) : baseReg (T:=T) j ≠ slot i := by
  intro eq
  have h := congrArg Fin.val eq
  simp [baseReg,slot] at h
  omega

private theorem scratch_inj (i j : ℕ) (hi : i<T+1) (hj : j<T+1)
    (eq : scratch (K:=K) (V:=V) (T:=T) i=scratch j) : i=j := by
  have := congrArg Fin.val eq
  simpa [scratch,Fin.ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using this

private theorem base_eq {s t : Mem K V T F} (heap : s.heap=t.heap)
    (regs : ∀ j, s.reg (baseReg j)=t.reg (baseReg j)) : s.base=t.base := by
  simp only [Store.base,Store.mk.injEq]
  exact ⟨funext regs,heap⟩

def set (K T F : ℕ) (e : Scalar V) (j : Fin 9) : Routine (Registers K V T) F :=
  Routine.seq (io 0) (Assignment.sequence (io 0) F (e.ops slot scratch 0))
    ((Assignment.copy (scratch 0) (io j)).routine F)

theorem set_runs (e : Scalar V) (j : Fin 9) (v : Fin V → ℝ) {s : Mem K V T F}
    (typed : Typed s v) (fits : e.cells ≤ T+1) :
    ∃ u, (set K T F e j).Runs s u (2*e.cells+2) s.size ∧
      u.base=s.base.put (port j) (.scalar (e.eval v)) ∧ Typed u v := by
  obtain ⟨m,run,value,kept⟩ := e.execute slot scratch 0 v s typed
    (fun x i _ _ => banks x i) (fun i j _ hi _ hj => scratch_inj i j (by omega) (by omega))
  obtain ⟨walk,heap⟩ := Assignment.sequence_runs (io 0) _ run
  let u := m.put (io j) (.scalar (e.eval v))
  have write : (Assignment.copy (scratch 0) (io j)).eval m=some u := by simp [Assignment.eval,value,u]
  have same : m.size=s.size := congrArg (fun h : Finmap (fun _ : ℕ => Fin F → Word) => h.keys.card) heap
  have mBase := base_eq heap (fun a => kept _ (fun i _ _ => leftScratch a i))
  have reads (a : Fin V) := (kept _ (fun i _ _ => banks a i)).trans (typed a)
  refine ⟨u,(Routine.seq_runs (io 0) walk (Assignment.runs write)).mono ?_ ?_,?_,?_⟩
  · rw [Expr.ops_length]
  · simp [same]
  · rw [←mBase]
    simp only [u,Store.put,Store.base,Store.mk.injEq,and_true]
    funext a
    by_cases eq : a=port j
    · subst a; simp [io,baseReg]
    · have ne : Fin.castAdd (V+(T+1)) a ≠ io (K:=K) j := fun h => eq (Fin.castAdd_inj.mp h)
      simp [Function.update_of_ne eq,Function.update_of_ne ne]
  · intro a
    have ne : slot (K:=K) (T:=T) a ≠ io j := (leftSlot (port j) a).symm
    simpa [u,Store.put,Function.update_of_ne ne] using reads a

def args (K T F : ℕ) (a b : Scalar V) : Routine (Registers K V T) F :=
  Routine.seq (io 0) (set K T F a 1) (set K T F b 2)

theorem args_runs (a b : Scalar V) (v : Fin V → ℝ) {s : Mem K V T F}
    (typed : Typed s v) (fa : a.cells ≤ T+1) (fb : b.cells ≤ T+1) :
    ∃ u, (args K T F a b).Runs s u (2*(a.cells+b.cells)+5) s.size ∧
      saved u.base=saved s.base ∧ Argument u.base (a.eval v,b.eval v) ∧ Typed u v := by
  obtain ⟨z,one,src,middle⟩ := set_runs a 1 v typed fa
  obtain ⟨u,two,dst,valid⟩ := set_runs b 2 v middle fb
  have same : z.size=s.size := congrArg (fun m : Memory K F => m.heap.keys.card) src
  have repr : saved u.base=saved s.base := by
    rw [dst,src]
    exact (saved_load 2 _ _).trans (saved_load 1 _ _)
  refine ⟨u,(Routine.seq_runs (io 0) one two).mono (by omega) (by simp [same]),repr,?_,valid⟩
  rw [dst,src]
  simp [Argument,Pair,Store.put,Store.base,port,Function.update]

end DCH.Primal.Physical.Workspace
