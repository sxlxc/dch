module
public import DCH.Unified.Merger.MergerBands.Banks
import Mathlib.Tactic

/-! A fixed list of clear, copy and field-read instructions fills a fresh
register bank. Each instruction reads the original bank and the same heap.
The output is independent of the initial contents of the new registers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.FrontWire
open PointerMachine DCH.Unified.JoinDelete MergerBands
open scoped Classical

inductive Source (m : ℕ)
  | clear
  | copy (i : Fin m)
  | read (i : Fin m) (field : Fin 10)

variable {m n : ℕ}

def Source.Gives (s : Store m 10) (w : Word) : Source m → Prop
  | .clear => w = .nil
  | .copy i => w = s.reg i
  | .read i f => ∃ a row, s.reg i = .ptr a ∧ s.heap.lookup a = some row ∧ row f = w

def Source.code (dst : Fin n) : Source m → Routine (m+n) 10
  | .clear => rClear (Banks.right m n dst)
  | .copy i => rCopy (Fin.castAdd n i) (Banks.right m n dst)
  | .read i f => rRead (Fin.castAdd n i) f (Banks.right m n dst)

def Load (s : Store m 10) (spec : Fin n → Source m) (target : Fin n → Word) : Prop :=
  ∀ i, (spec i).Gives s (target i)

variable {s : Store m 10} {spec : Fin n → Source m} {target : Fin n → Word}

private theorem write (a : Store m 10) (regs : Fin n → Word) (dst : Fin n) (w : Word) :
    (a.extend regs).put (Banks.right m n dst) w = a.extend (Function.update regs dst w) := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have ne : Fin.castAdd n j ≠ Banks.right m n dst := by
      intro e
      have h : j.val = m + dst.val := congrArg Fin.val e
      omega
    simp [Store.extend,ne]
  have eq : Fin.natAdd m j = Banks.right m n dst ↔ j = dst :=
    (Banks.right m n).injective.eq_iff
  simp [Store.extend,Function.update_apply,eq]

theorem Source.runs {src : Source m} {w : Word} (ok : src.Gives s w)
    (regs : Fin n → Word) (dst : Fin n) :
    (src.code dst).Runs (s.extend regs) (s.extend (Function.update regs dst w)) 1 s.size := by
  rw [←write]
  cases src with
  | clear =>
    obtain rfl : w = .nil := ok
    exact rClear_runs _ _
  | copy i =>
    obtain rfl : w = s.reg i := ok
    have eq : (s.extend regs).reg (Fin.castAdd n i) = s.reg i := by simp [Store.extend]
    rw [←eq]
    exact rCopy_runs _ _ _
  | read i f =>
    obtain ⟨a,row,ptr,lk,rfl⟩ := ok
    exact rRead_runs _ _ _ _ (by simpa [Store.extend] using ptr) lk

def loadList (src : Fin n → Source m) : List (Fin n) → Routine (m+n) 10
  | [] => .skip _ _
  | i :: is => .seq (Banks.right m n i) ((src i).code i) (loadList src is)

theorem loadList_runs (ok : Load s spec target) (is : List (Fin n)) (regs : Fin n → Word) :
    (loadList spec is).Runs (s.extend regs)
      (s.extend (fun i => if i ∈ is then target i else regs i)) (2 * is.length) s.size := by
  induction is generalizing regs with
  | nil =>
    simp only [loadList,List.not_mem_nil,ite_false]
    exact Routine.skip_runs _
  | cons i is ih =>
    have eq : (fun j => if j ∈ i :: is then target j else regs j) =
        (fun j => if j ∈ is then target j else Function.update regs i (target i) j) := by
      funext j
      by_cases mem : j ∈ is <;> by_cases same : j = i <;> simp_all only
        [List.mem_cons,or_true,or_false,ite_true,ite_false,Function.update_apply]
    rw [eq,loadList,List.length_cons,show 2*(is.length+1) = 1+1+2*is.length by omega]
    exact (Routine.seq_runs _ (Source.runs (ok i) regs i) (ih _)).mono le_rfl (max_le le_rfl le_rfl)

def fill (src : Fin n → Source m) := loadList src (List.finRange n)

theorem fill_runs (ok : Load s spec target) (regs : Fin n → Word) :
    (fill spec).Runs (s.extend regs) (s.extend target) (2*n) s.size := by
  simpa only [fill,List.mem_finRange,ite_true,List.length_finRange] using
    loadList_runs ok (List.finRange n) regs

def pair {p : ℕ} (x : Fin n → Source m) (y : Fin p → Source m) : Fin (n+p) → Source m :=
  Fin.addCases x y

theorem Load.pair {p : ℕ} {src : Fin p → Source m} {values : Fin p → Word}
    (first : Load s spec target) (last : Load s src values) (h : HeapFrame.Rows 10) :
    Load s (FrontWire.pair spec src) (Banks.store target values h).reg := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [FrontWire.pair,Banks.store,Store.extend] using first j
  simpa [FrontWire.pair,Banks.store,Store.extend] using last j

end DCH.Unified.Merger.TwoPhaseEngine.FrontWire
