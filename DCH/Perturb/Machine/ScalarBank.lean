module

public import DCH.Perturb.Machine.Sign
public import DCH.Machine.Expression
public import DCH.Machine.RegisterBank
import Mathlib.Tactic

/-! A fixed scalar expression can be evaluated into any term register from
an independent bank of input operands, leaving the other term registers intact. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical
open PointerMachine
namespace ScalarBank

abbrev extra (V C : ℕ) := V + (C+1)
abbrev registers (N V C : ℕ) := width N + extra V C

def slot (V C : ℕ) (j : Reg N) : Fin (registers N V C) := Fin.castAdd (extra V C) j
def input (N C : ℕ) (v : Fin V) : Fin (registers N V C) := Fin.natAdd _ (Fin.castAdd (C+1) v)
def aux (N V C i : ℕ) : Fin (registers N V C) := Fin.natAdd _ (Fin.natAdd _ ⟨min i C,by omega⟩)

private theorem input_ne_aux (v : Fin V) (i : ℕ) : input N C v≠aux N V C i := by
  intro h; have eq := congrArg Fin.val h; simp [input,aux] at eq; omega
private theorem slot_ne_aux (v : Reg N) (i : ℕ) : slot V C v≠aux N V C i := by
  intro h; have eq := congrArg Fin.val h; simp [slot,aux] at eq; omega
private theorem input_ne_slot (v : Fin V) (j : Reg N) : input N C v≠slot V C j := by
  intro h; have eq := congrArg Fin.val h; simp [slot,input] at eq; omega

def Typed (val : Fin V → ℝ) (s : Store (registers N V C) F) := ∀ x,s.reg (input N C x)=.scalar (val x)

def write (e : PointerMachine.Expr (Fin V)) (dst : Reg N) (C F : ℕ) : Routine (registers N V C) F :=
  Routine.seq (slot V C (tmp N 0)) (Assignment.sequence (slot V C (tmp N 0)) F (e.ops (input N C) (aux N V C) 0))
    ((Assignment.copy (aux N V C 0) (slot V C dst)).routine F)

theorem write_run (e : PointerMachine.Expr (Fin V)) (dst : Reg N) (cap : e.cells≤C) (val : Fin V→ℝ)
    (s : Store (registers N V C) F) (typed : Typed val s) :
    ∃ t, (write e dst C F).Runs s t (2*e.cells+2) s.size ∧ t.heap=s.heap ∧ Typed val t ∧
      t.reg (slot V C dst)=.scalar (e.eval val) ∧ ∀ j : Reg N, j≠dst → t.reg (slot V C j)=s.reg (slot V C j) := by
  obtain ⟨u,ev,out,keep⟩ := e.execute (input N C) (aux N V C) 0 val s typed
    (fun x i _ _ => input_ne_aux x i) (fun i j _ hi _ hj eq => by
      have q := congrArg Fin.val eq
      simp [aux,min_eq_left (show i≤C by omega),min_eq_left (show j≤C by omega)] at q
      exact q)
  obtain ⟨first,he⟩ := Assignment.sequence_runs (slot V C (tmp N 0)) _ ev
  let t := u.put (slot V C dst) (.scalar (e.eval val))
  have copy : (Assignment.copy (aux N V C 0) (slot V C dst)).eval u=some t := by simp [Assignment.eval,out,t]
  have sz : u.size=s.size := by simp [Store.size,he]
  have run := Routine.seq_runs (slot V C (tmp N 0)) first (Assignment.runs copy)
  refine ⟨t,?_,he,?_,by simp [t,Store.put],?_⟩
  · simpa [write,PointerMachine.Expr.ops_length,sz,Nat.add_assoc] using run
  · intro x
    exact (Function.update_of_ne (input_ne_slot x dst) ..).trans
      ((keep _ (fun i _ _ => input_ne_aux x i)).trans (typed x))
  · intro j ne
    exact (Function.update_of_ne (fun eq => ne (Fin.castAdd_inj.mp eq)) ..).trans (keep _ (fun i _ _ => slot_ne_aux j i))

end ScalarBank
end DCH.Perturb.Sparse.Physical
