module
public import DCH.Unified.Merger.Splitter.ProbePair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical
open OracleArray.ProbeTree ProtectedSearch
namespace Scalar

abbrev Idx := Fin 24
abbrev Regs := Idx → ℕ
abbrev NumList := List ℕ
def port (i : Idx) : Fin 32 := Fin.castAdd 8 i

inductive Pile (f : Rows) : Word → NumList → Rows → Prop
  | nil : Pile f .nil [] f
  | cons {p a xs g} {r : Record} {n : ℕ}
      (tail : Pile f p xs g) (fresh : a ∉ g)
      (val : r 0 = .scalar n) (link : r 1 = p) :
      Pile f (.ptr a) (n::xs) (g.insert a r)

structure Enc (f : Rows) (s : Mem) (v : Regs) (xs ys : NumList) : Prop where
  num : ∀ i, s.reg (port i) = .scalar (v i)
  nil : s.reg 26 = .nil
  piles : ∃ g, Pile f (s.reg 25) ys g ∧ Pile g (s.reg 24) xs s.heap

theorem Enc.clear {f s v} (a : Enc f s v [] []) : s.heap = f := by
  obtain ⟨g,y,x⟩ := a.piles
  generalize ex : s.heap = h at x ⊢
  generalize hx : s.reg 24 = p at x
  generalize hy : s.reg 25 = q at y
  cases x
  cases y
  rfl

def Sim (P : Code) (a b : Regs) (xs ys us vs : NumList) (w : ℕ) : Prop :=
  ∀ ⦃s : Mem⦄ ⦃f : Rows⦄, Enc f s a xs ys →
    ∃ t, P.Runs s t w (s.size+w) ∧ Enc f t b us vs

variable {a b c : Regs} {xs ys us vs ls rs : NumList} {P Q : Code} {w k : ℕ}

theorem Sim.weaken (r : Sim P a b xs ys us vs w) (le : w ≤ k) :
    Sim P a b xs ys us vs k := by
  intro s f h
  obtain ⟨t,run,b'⟩ := r h
  exact ⟨t,run.mono le (by omega),b'⟩

theorem Sim.seq (r : Sim P a b xs ys us vs w) (q : Sim Q b c us vs ls rs k) :
    Sim (Routine.seq 26 P Q) a c xs ys ls rs (w+1+k) := by
  intro s f h
  obtain ⟨t,run,b'⟩ := r h
  obtain ⟨u,run',c'⟩ := q b'
  have := run.output_size
  exact ⟨u,(Routine.seq_runs 26 run run').mono le_rfl (by omega),c'⟩

theorem Sim.branch {test : Comparison 32} {flag : Bool}
    (cmp : ∀ {s f}, Enc f s a xs ys → test.target s = some flag)
    (r : Sim (if flag then P else Q) a b xs ys us vs w) :
    Sim (Routine.branch test P Q) a b xs ys us vs (w+1) := by
  intro s f h
  obtain ⟨t,run,b'⟩ := r h
  exact ⟨t,(Routine.branch_runs (cmp h) run).mono le_rfl (by omega),b'⟩

theorem Sim.stop {x y : Fin 32}
    (eq : ∀ {s f}, Enc f s a xs ys → s.reg x = s.reg y) :
    Sim (repeatWhileNeq x y 26 P) a a xs ys xs ys 1 := by
  intro s f h
  exact ⟨s,(whileNeq_done (eq h)).mono le_rfl (by omega),h⟩

theorem Sim.more {x y : Fin 32} (ne : ∀ {s f}, Enc f s a xs ys → s.reg x ≠ s.reg y)
    (r : Sim P a b xs ys us vs w) (q : Sim (repeatWhileNeq x y 26 P) b c us vs ls rs k) :
    Sim (repeatWhileNeq x y 26 P) a c xs ys ls rs (w+2+k) := by
  intro s f h
  obtain ⟨t,run,b'⟩ := r h
  obtain ⟨u,run',c'⟩ := q b'
  have := run.output_size
  exact ⟨u,(whileNeq_step (ne h) run run').mono le_rfl (by omega),c'⟩

/-- Straight-line scalar code. Subtraction saturates at zero, as in the
natural-number replay. The compiler inserts the required comparison. -/
inductive Block
  | skip
  | set (i : Idx) (n : ℕ)
  | copy (i d : Idx)
  | add (i j d : Idx)
  | sub (i j d : Idx)
  | seq (first second : Block)
  | lt (i j : Idx) (yes no : Block)
  | eq (i j : Idx) (yes no : Block)

def Block.eval : Block → Regs → Regs
  | .skip, v => v
  | .set i n,v => Function.update v i n
  | .copy i d,v => Function.update v d (v i)
  | .add i j d,v => Function.update v d (v i + v j)
  | .sub i j d,v => Function.update v d (v i - v j)
  | .seq p q,v => q.eval (p.eval v)
  | .lt i j p q,v => if v i < v j then p.eval v else q.eval v
  | .eq i j p q,v => if v i = v j then p.eval v else q.eval v

def Block.code : Block → Code
  | .skip => .skip 32 10
  | .set i n => Assignment.routine (.constant n (port i)) 10
  | .copy i d => Assignment.routine (.copy (port i) (port d)) 10
  | .add i j d => Assignment.routine (.arithmetic .add (port i) (port j) (port d)) 10
  | .sub i j d => Routine.branch (.less (port i) (port j)) (Assignment.routine (.constant 0 (port d)) 10)
      (Assignment.routine (.arithmetic .sub (port i) (port j) (port d)) 10)
  | .seq p q => Routine.seq 26 p.code q.code
  | .lt i j p q => Routine.branch (.less (port i) (port j)) p.code q.code
  | .eq i j p q => Routine.branch (.equal (port i) (port j)) p.code q.code

def Block.cost : Block → ℕ
  | .skip => 0
  | .set .. | .copy .. | .add .. => 1
  | .sub .. => 2
  | .seq p q => p.cost+1+q.cost
  | .lt _ _ p q | .eq _ _ p q => max p.cost q.cost+1

theorem port_lt (i : Idx) : (port i).val < 24 := i.isLt

theorem assign {op : Assignment 32} {d : Idx} {n : ℕ}
    (ex : ∀ {s f}, Enc f s a xs ys →
      op.eval s = some (s.put (port d) (.scalar n))) :
    Sim (op.routine 10) a (Function.update a d n) xs ys xs ys 1 := by
  intro s f h
  refine ⟨_,(Assignment.runs (ex h)).mono le_rfl (by omega),?_,?_,?_⟩
  · intro i
    by_cases e : i = d
    · subst i; simp [Store.put]
    have ne : port i ≠ port d := fun eq => e (Fin.ext (congrArg (Fin.val (n:=32)) eq))
    simp [Store.put,Function.update_of_ne ne,Function.update_of_ne e,h.num]
  · have := port_lt d
    simp [Store.put,Function.update_of_ne (show (26 : Fin 32) ≠ port d by omega),h.nil]
  · have := port_lt d
    simpa [Store.put,Function.update_of_ne (show (24 : Fin 32) ≠ port d by omega),
      Function.update_of_ne (show (25 : Fin 32) ≠ port d by omega)] using h.piles

theorem Block.sound (B : Block) (v : Regs) : Sim B.code v (B.eval v) xs ys xs ys B.cost := by
  induction B generalizing v with
  | skip => intro s f h; exact ⟨_,Routine.skip_runs _,h⟩
  | set => exact assign (fun _ => rfl)
  | copy => exact assign (fun h => by simp [Assignment.eval,h.num])
  | add => exact assign (fun h => by simp [Assignment.eval,h.num,Arithmetic.eval])
  | sub i j d =>
    simp only [code,eval,cost]
    by_cases e : v i < v j
    · rw [Nat.sub_eq_zero_of_le e.le]
      apply Sim.branch (flag:=true) (w:=1) (fun h => by simp [Comparison.target,h.num,e])
      exact assign (fun _ => by simp [Assignment.eval])
    · apply Sim.branch (flag:=false) (w:=1) (fun h => by simp [Comparison.target,h.num,e])
      exact assign (fun h => by simp [Assignment.eval,h.num,Arithmetic.eval,Nat.cast_sub (le_of_not_gt e)])
  | seq p q ih jh => exact (ih _).seq (jh _)
  | lt i j p q ih jh =>
    simp only [code,eval,cost]
    split <;> rename_i e
    · exact Sim.branch (flag:=true) (fun h => by simp [Comparison.target,h.num,e])
        ((ih v).weaken (le_max_left ..))
    · exact Sim.branch (flag:=false) (fun h => by simp [Comparison.target,h.num,e])
        ((jh v).weaken (le_max_right ..))
  | eq i j p q ih jh =>
    simp only [code,eval,cost]
    split <;> rename_i e
    · exact Sim.branch (flag:=true) (fun h => by simp [Comparison.target,h.num,e])
        ((ih v).weaken (le_max_left ..))
    · exact Sim.branch (flag:=false) (fun h => by simp [Comparison.target,h.num,e])
        ((jh v).weaken (le_max_right ..))

def ops : List Block → Block
  | [] => .skip
  | p::ps => .seq p (ops ps)

end Scalar
end DCH.Unified.Merger.Splitter
