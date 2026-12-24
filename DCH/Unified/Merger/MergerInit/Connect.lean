module

public import DCH.Unified.Merger.MergerInit.Stream
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Connect
variable {m n : ℕ}
abbrev Link (m n : ℕ) := Fin m × Fin n

def wire (g : Fin n) : List (Link m n) → Routine (m+n) 10
  | [] => Routine.skip _ _
  | (i,j)::xs => .seq (Banks.right m n g) (rCopy (Fin.castAdd n i) (Banks.right m n j)) (wire g xs)

def load (a : Fin m → Word) (b : Fin n → Word) : List (Link m n) → (Fin n → Word)
  | [] => b
  | (i,j)::xs => load a (Function.update b j (a i)) xs

theorem wire_runs (g : Fin n) (a : Fin m → Word) (b : Fin n → Word) (h : Rows 10)
    (xs : List (Link m n)) :
    (wire g xs).Runs (Banks.store a b h) (Banks.store a (load a b xs) h) (2*xs.length) h.keys.card := by
  induction xs generalizing b with
  | nil => exact Routine.skip_runs _
  | cons x xs ih =>
    obtain ⟨i,j⟩ := x
    have cp := rCopy_runs (Banks.store a b h) (Fin.castAdd n i) (Banks.right m n j)
    rw [Banks.left_reg,Banks.put_right] at cp
    exact (Routine.seq_runs _ cp (ih _)).mono (by rw [List.length_cons];omega) (max_le le_rfl le_rfl)

def link (p : Routine m 10) (q : Routine n 10) (g : Fin n) (xs : List (Link m n)) :
    Routine (m+n) 10 :=
  .seq (Banks.right m n g) (p.bank n) (.seq (Banks.right m n g) (wire g xs)
    (RegisterMap.program q (Banks.right m n)))

theorem link_runs {p : Routine m 10} {q : Routine n 10} (g : Fin n) (xs : List (Link m n))
    {s u : Store m 10} {b : Fin n → Word} {t : Store n 10} {k l x y : ℕ}
    (first : p.Runs s u k x)
    (next : q.Runs ⟨load u.reg b xs,u.heap⟩ t l y) :
    (link p q g xs).Runs (Banks.store s.reg b s.heap) (Banks.store u.reg t.reg t.heap)
      (k+1+(2*xs.length+1+l)) (max x (max u.size y)) :=
  Routine.seq_runs _ (p.bank_runs b first)
    (Routine.seq_runs _ (wire_runs g u.reg b u.heap xs) (Banks.right_runs next))

end Connect

def scanCandidatesRoutine (d : Bool) := Machine.seq (Machine.lift ((loadHeads d).toRoutine 8)) Sweep.routine

theorem scanCandidatesRoutine_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base : Rows 10} (side : Bool) (s : State) (src : Sources d root I loc base)
    (inc : Seed.Contains base s.heap) (ptr : s.reg (Machine.low 9) = .ptr root) :
    let n := 1+I.left.length+I.right.length
    ∃ t, (scanCandidatesRoutine side).Runs s t ((9*Sweep.rate+4)*n) (s.size+16*n) ∧
      Sweep.Output s.heap t.base (Ray.stream I side) := by
  obtain ⟨h,lk,x,y⟩ := src.cursors inc
  let m : Mem := s.base
  have p : m.reg 9 = .ptr root := ptr
  let u := (m.put 0 (h (if side then 1 else 2))).put 1 (h (if side then 2 else 1))
  have l : m.heap.lookup root = some h := lk
  have start : Machine.Run (Machine.lift ((loadHeads side).toRoutine 8)) m u 3 m.size :=
    Machine.bank (Step.sound _ _ (by simp +decide [loadHeads,Step.exec,Store.put,p,l,u])).1
  have first : Renew.Cursor u.heap (u.reg 0) (source I side) := by
    cases side <;> simp +decide [source,u,Store.put] <;> assumption
  have other : Renew.Cursor u.heap (u.reg 1) (source I (!side)) := by
    cases side <;> simp +decide [source,u,Store.put] <;> assumption
  have ne : source I (!side) ≠ [] := by cases side <;> simp [source,east,west,wrap]
  obtain ⟨v,go,out⟩ := Sweep.routine_runs first other ne
  obtain ⟨e,run⟩ := (start.then go) (s.extra (R:=16) (K:=Machine.K))
  unfold m at run
  rw [Store.extend_base] at run
  have len : (source I side).length + (source I (!side)).length =
      I.left.length+I.right.length+8 := by
    cases side <;> simp [source,west,east,wrap] <;> omega
  have sz : u.size = s.size := rfl
  have sz' : (s.base (R:=16) (K:=Machine.K)).size = s.size := rfl
  refine ⟨v.extend e,run.mono ?_ ?_,?_⟩
  · rw [Nat.add_mul _ 4,Nat.mul_assoc 9,Nat.mul_left_comm 9]
    have := Nat.mul_le_mul_left Sweep.rate (show 1+(source I side).length+(source I (!side)).length ≤
      9*(1+I.left.length+I.right.length) by omega)
    omega
  · cases side <;> simp [source,west,east,wrap] at * <;> omega
  rw [Store.base_extend];exact out

end DCH.Unified.Merger.MergerInit
