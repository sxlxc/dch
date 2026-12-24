module

public import DCH.Queries.Machine.Workspace
import Mathlib.Tactic

/-! Write a classified public answer to the nine ABI registers. Symbolic
coordinates are scalar expressions in the private working registers. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.Workspace
open PointerMachine

abbrev PointExpr (V : ℕ) := Scalar V × Scalar V
def pointValue (v : Fin V → ℝ) (p : PointExpr V) : Point := (p.1.eval v,p.2.eval v)

inductive Reply (V : ℕ)
  | done | empty | interior | isolated
  | extreme (p : PointExpr V)
  | endpoint (other : PointExpr V)
  | edge (a b : PointExpr V)
  | polygon (next prev : PointExpr V)
  | outside (a b c d : PointExpr V)

def Reply.value (v : Fin V → ℝ) : Reply V → Answer
  | .done => .done
  | .empty => .empty
  | .interior => .interior
  | .isolated => .vertex .isolated
  | .extreme p => .extreme (pointValue v p)
  | .endpoint p => .vertex (.endpoint (pointValue v p))
  | .edge a b => .edge ⟨pointValue v a,pointValue v b⟩
  | .polygon a b => .vertex (.polygon (pointValue v a) (pointValue v b))
  | .outside a b c d => .outside ⟨pointValue v a,pointValue v b⟩ ⟨pointValue v c,pointValue v d⟩

abbrev Field (V : ℕ) := Fin 9 × Scalar V

def Reply.fields : Reply V → List (Field V)
  | .done => [(0,.const 0)]
  | .empty => [(0,.const 1)]
  | .interior => [(0,.const 4)]
  | .isolated => [(0,.const 6)]
  | .extreme p => [(0,.const 2),(1,p.1),(2,p.2)]
  | .endpoint p => [(0,.const 7),(1,p.1),(2,p.2)]
  | .edge a b => [(0,.const 5),(1,a.1),(2,a.2),(3,b.1),(4,b.2)]
  | .polygon a b => [(0,.const 8),(1,a.1),(2,a.2),(3,b.1),(4,b.2)]
  | .outside a b c d => [(0,.const 3),(1,a.1),(2,a.2),(3,b.1),(4,b.2),(5,c.1),(6,c.2),(7,d.1),(8,d.2)]

def publish (K T F : ℕ) : List (Field V) → Routine (Registers K V T) F
  | [] => Routine.skip _ _
  | (j,e)::xs => Routine.seq (io 0) (set K T F e j) (publish K T F xs)

def storeFields (v : Fin V → ℝ) (s : Memory K F) : List (Field V) → Memory K F
  | [] => s
  | (j,e)::xs => storeFields v (load j (e.eval v) s) xs

def fieldTime : List (Field V) → ℕ
  | [] => 0
  | (_,e)::xs => 2*e.cells+3+fieldTime xs

theorem publish_runs (xs : List (Field V)) (v : Fin V → ℝ) {s : Mem K V T F}
    (typed : Typed s v) (fits : ∀ z ∈ xs, z.2.cells≤T+1) :
    ∃ u, (publish K T F xs).Runs s u (fieldTime xs) s.size ∧ u.base=storeFields v s.base xs := by
  induction xs generalizing s with
  | nil => exact ⟨s,Routine.skip_runs _,rfl⟩
  | cons z xs ih =>
    obtain ⟨j,e⟩ := z
    obtain ⟨m,first,same,values⟩ := set_runs e j v typed (fits _ List.mem_cons_self)
    obtain ⟨u,rest,out⟩ := ih values (fun z hz => fits z (.tail _ hz))
    have size : m.size=s.size := congrArg (fun x : Memory K F => x.heap.keys.card) same
    refine ⟨u,(Routine.seq_runs (io 0) first rest).mono (by simp [fieldTime,Nat.add_assoc]) (by simp [size]),?_⟩
    rw [out,same]
    rfl

theorem storeFields_saved (xs : List (Field V)) (v : Fin V → ℝ) (s : Memory K F) :
    saved (storeFields v s xs)=saved s := by
  induction xs generalizing s with
  | nil => rfl
  | cons z xs ih => exact (ih _).trans (saved_load ..)

theorem Reply.fields_correct (r : Reply V) (v : Fin V → ℝ) (s : Memory K F) :
    Output (storeFields v s r.fields) (r.value v) := by
  cases r <;> constructor
  all_goals first
    | solve | simp [Reply.fields,storeFields,load,Store.put,port,Function.update,Expr.eval,Reply.value,HullProgram.answerFields]
    | intro i h
  all_goals
    simp only [Reply.value,HullProgram.answerFields,List.length_cons,List.length_nil] at h
    interval_cases i <;>
      simp [Reply.fields,storeFields,load,Store.put,Function.update,port,Reply.value,HullProgram.answerFields,pointValue]

end DCH.Primal.Physical.Workspace
