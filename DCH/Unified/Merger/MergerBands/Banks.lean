module

public import DCH.Unified.Merger.CertRefine.Tape
public import DCH.Unified.Merger.CertRefine.Credit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

/- Execute the first bank and then the second on the same heap. -/
namespace Banks
variable {m n : ℕ}

def right (m n : ℕ) : Fin n ↪ Fin (m+n) :=
  ⟨Fin.natAdd m,fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩

def join (p : Routine m 10) (q : Routine n 10) (guard : Fin n) : Routine (m+n) 10 :=
  .seq (right m n guard) (p.bank n) (RegisterMap.program q (right m n))

def store (a : Fin m → Word) (b : Fin n → Word) (h : Rows 10) : Store (m+n) 10 :=
  (⟨a,h⟩ : Store m 10).extend b

@[simp] theorem left_reg (a : Fin m → Word) (b : Fin n → Word) (h : Rows 10) (i : Fin m) :
    (store a b h).reg (Fin.castAdd n i) = a i := by simp [store,Store.extend]

@[simp] theorem right_reg (a : Fin m → Word) (b : Fin n → Word) (h : Rows 10) (i : Fin n) :
    (store a b h).reg (right m n i) = b i := by
  change Fin.addCases (motive:=fun _ => Word) a b (Fin.natAdd m i) = b i
  simp

private theorem ext {s t : Store m 10} (a : s.reg = t.reg) (b : s.heap = t.heap) :
    s = t := by cases s; cases t; simp_all

theorem right_runs {q : Routine n 10} {a : Fin m → Word} {b : Fin n → Word}
    {h : Rows 10} {t : Store n 10} {l y : ℕ} (next : q.Runs ⟨b,h⟩ t l y) :
    (RegisterMap.program q (right m n)).Runs (store a b h) (store a t.reg t.heap) l y := by
  let v := store a b h
  have mid : RegisterMap.gather (right m n) v = ⟨b,h⟩ := by
    simp [RegisterMap.gather,v,Function.comp_def,show (store a b h).heap = h from rfl]
  have go := RegisterMap.runs q (right m n) v.reg next
  rw [← mid,RegisterMap.store_gather] at go
  have eq : RegisterMap.store (right m n) v.reg t = store a t.reg t.heap := by
    apply ext
    · funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have ne (z : Fin n) : right m n z ≠ Fin.castAdd n j := by
          intro e
          have h := congrArg Fin.val e
          change m + z.val = j.val at h
          omega
        exact (RegisterMap.outside _ _ _ ne).trans ((left_reg ..).trans (left_reg ..).symm)
      exact (RegisterMap.inside (right m n) v.reg t.reg j).trans (right_reg ..).symm
    · rfl
  rw [eq] at go
  exact go

theorem runs {p : Routine m 10} {q : Routine n 10} (guard : Fin n)
    {s u : Store m 10} {b : Fin n → Word} {t : Store n 10} {k l x y : ℕ}
    (first : p.Runs s u k x) (next : q.Runs ⟨b,u.heap⟩ t l y) :
    (join p q guard).Runs (store s.reg b s.heap) (store u.reg t.reg t.heap)
      (k+1+l) (max x y) := by
  have go := right_runs (a:=u.reg) next
  exact Routine.seq_runs _ (p.bank_runs b first) go

/-- Forward a result pointer across bank boundaries before invoking the consumer. -/
def feed (p : Routine m 10) (q : Routine n 10) (src : Fin m) (dst : Fin n) :
    Routine (m+n) 10 :=
  .seq (right m n dst) (p.bank n) (.seq (right m n dst)
    (rCopy (Fin.castAdd n src) (right m n dst)) (RegisterMap.program q (right m n)))

theorem feed_runs {p : Routine m 10} {q : Routine n 10} (src : Fin m) (dst : Fin n)
    {s u : Store m 10} {b : Fin n → Word} {t : Store n 10} {k l x y : ℕ}
    (first : p.Runs s u k x)
    (next : q.Runs (Store.put ⟨b,u.heap⟩ dst (u.reg src)) t l y) :
    (feed p q src dst).Runs (store s.reg b s.heap) (store u.reg t.reg t.heap)
      (k+1+(1+1+l)) (max x (max u.size y)) := by
  let v := store u.reg b u.heap
  let b' := Function.update b dst (u.reg src)
  have eq : v.put (right m n dst) (v.reg (Fin.castAdd n src)) = store u.reg b' u.heap := by
    apply ext
    · funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have ne : Fin.castAdd n j ≠ right m n dst := by
          intro e
          have h := congrArg Fin.val e
          change j.val = m + dst.val at h
          omega
        simp [Store.put,ne,v]
      change (v.put (right m n dst) (v.reg (Fin.castAdd n src))).reg (right m n j) = (store u.reg b' u.heap).reg (right m n j)
      by_cases e : j = dst
      · subst j; simp [v,Store.put,b']
      simp [v,Store.put,b',e,show right m n j ≠ right m n dst from fun eq => e ((right m n).injective eq)]
    · rfl
  have copy := rCopy_runs v (Fin.castAdd n src) (right m n dst)
  rw [eq] at copy
  have go := right_runs (a:=u.reg) (b:=b') (h:=u.heap) next
  exact Routine.seq_runs _ (p.bank_runs b first) (Routine.seq_runs _ copy go)

end Banks
end DCH.Unified.Merger.MergerBands
