module

public import DCH.Unified.Merger.MergerInit.Events
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Machine
open DCH.Perturb.Sparse.Physical (encode)

abbrev K := predRegs polyOrient + symCmpXRegs
abbrev Code := Routine (16+K) 10
abbrev Extra := Fin K → Word
abbrev R := Fin 16
def low (r : R) := Fin.castAdd K r
def high := Banks.right 16 K

/-- The low bank is the entire persistent register interface of each pass. -/
def Run (p : Code) (s t : Mem) (k n : ℕ) :=
  ∀ e : Extra, ∃ f : Extra, p.Runs (s.extend e) (t.extend f) k n

def lift (p : CertRefine.Program) : Code := p.bank K
def seq (p q : Code) : Code := .seq (low 8) p q
def branch (i j : R) (p q : Code) : Code := .branch (.equal (low i) (low j)) p q
def loop (i j : R) (p : Code) : Code := repeatWhileNeq (low i) (low j) (low 8) p

variable {p q : Code} {s t u : Mem} {k l n m : ℕ} {i j : R}

theorem bank {a : CertRefine.Program} (h : a.Runs s t k n) : Run (lift a) s t k n :=
  fun e => ⟨_,a.bank_runs e h⟩

theorem Run.mono (h : Run p s t k n) (a : k ≤ l) (b : n ≤ m) : Run p s t l m := by
  intro e;obtain ⟨f,r⟩ := h e;exact ⟨f,r.mono a b⟩

theorem Run.then (h : Run p s t k n) (g : Run q t u l m) : Run (seq p q) s u (k+1+l) (max n m) := by
  intro e;obtain ⟨f,r⟩ := h e;obtain ⟨z,v⟩ := g f;exact ⟨z,Routine.seq_runs _ r v⟩

@[simp] theorem read_low (s : Mem) (e : Extra) (i : R) : (s.extend e).reg (low i) = s.reg i :=
  Banks.left_reg ..

theorem cond {b : Bool} (test : s.reg i = s.reg j ↔ b = true)
    (go : Run (if b then p else q) s t k n) : Run (branch i j p q) s t (k+1) (max s.size n) := by
  intro e
  obtain ⟨f,r⟩ := go e
  refine ⟨f,Routine.branch_runs (b:=b) (c:=.equal (low i) (low j)) ?_ r⟩
  cases b <;> simp [Comparison.target,test]

theorem done (e : s.reg i = s.reg j) : Run (loop i j p) s s 1 s.size :=
  fun f => ⟨f,whileNeq_done (by simp [e])⟩

theorem more (e : s.reg i ≠ s.reg j) (a : Run p s t k n) (b : Run (loop i j p) t u l m) :
    Run (loop i j p) s u (k+2+l) (max (max s.size n) (max t.size m)) := by
  intro f
  obtain ⟨g,x⟩ := a f
  obtain ⟨z,y⟩ := b g
  exact ⟨z,whileNeq_step (by simpa using e) x y⟩

def point (h : Rows 10) (w : Word) (p : TaggedPoint) :=
  ∃ a, w = .ptr a ∧ TaggedPointRow h a p

abbrev Tap := R × Fin 10 × Fin K

def loads : List Tap → Code
  | [] => Routine.skip _ _
  | (i,f,d)::xs => seq (rRead (low i) f (high d)) (loads xs)

def Fetch (s : Mem) (x : Tap) (w : Word) : Prop :=
  ∃ a r, s.reg x.1 = .ptr a ∧ s.heap.lookup a = some r ∧ r x.2.1 = w

theorem loads_runs (s : Mem) (xs : List Tap) (valid : ∀ x ∈ xs, ∃ w, Fetch s x w)
    (nd : (xs.map fun x => x.2.2).Nodup) (e : Extra) :
    ∃ f : Extra, (loads xs).Runs (s.extend e) (s.extend f) (2*xs.length) s.size ∧
      (∀ x ∈ xs, ∀ w, Fetch s x w → f x.2.2 = w) ∧
      ∀ d, d ∉ xs.map (fun x => x.2.2) → f d = e d := by
  induction xs generalizing e with
  | nil => exact ⟨e,Routine.skip_runs _,by simp,by simp⟩
  | cons x xs ih =>
    rcases x with ⟨i,j,d⟩
    obtain ⟨w,a,r,p,lk,rfl⟩ := valid _ List.mem_cons_self
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    let z := Function.update e d (r j)
    have read : (rRead (low i) j (high d)).Runs (s.extend e) (s.extend z) 1 s.size := by
      have go := rRead_runs (s.extend e) (low i) j (high d) ((read_low ..).trans p) lk
      rw [show (s.extend e).put (high d) (r j) = s.extend z from Banks.put_right ..] at go
      exact go
    obtain ⟨f,go,ok,save⟩ := ih (fun _ m => valid _ (.tail _ m)) tail z
    refine ⟨f,(Routine.seq_runs _ read go).mono (by rw [List.length_cons];omega)
      (max_le le_rfl le_rfl),?_,?_⟩
    · intro x m w hw
      rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨b,v,p',lk',rfl⟩ := hw
        obtain rfl := Word.ptr.inj (p.symm.trans p')
        obtain rfl := Option.some.inj (lk.symm.trans lk')
        exact (save d fresh).trans (Function.update_self ..)
      exact ok x m w hw
    intro b no
    obtain ⟨ne,abs⟩ := not_or.mp (mt List.mem_cons.mpr no)
    exact (save b abs).trans (Function.update_of_ne ne ..)

def call {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) (ι : Fin (predRegs P) ↪ Fin K)
    (xs : List Tap) (d : R) : Code :=
  seq (loads xs) (seq (RegisterMap.program (predRoutine P) (ι.trans high))
    (rCopy (high (ι outReg)) (low d)))

theorem call_runs {k : ℕ} (P : MvPolynomial (Fin k × Bool) ℝ) (ι : Fin (predRegs P) ↪ Fin K)
    (xs : List Tap) (d : R) (args : Fin k → TaggedPoint)
    (valid : ∀ x ∈ xs, ∃ w, Fetch s x w)
    (nd : (xs.map fun x => x.2.2).Nodup)
    (ready : ∀ f : Extra, (∀ x ∈ xs, ∀ w, Fetch s x w → f x.2.2 = w) →
      ∀ i, f (ι (argXReg i)) = .scalar (args i).pt.1 ∧
        f (ι (argYReg i)) = .scalar (args i).pt.2 ∧
        f (ι (argTagReg i)) = .scalar ((args i).tag.code : ℝ)) :
    Run (call P ι xs d) s (s.put d (.scalar (encode (decidePred P args))))
      (2*xs.length+1+(predClock P+1+1)) s.size := by
  intro e
  obtain ⟨f,load,ok,_⟩ := loads_runs s xs valid nd e
  let u := s.extend f
  let ι' := ι.trans high
  have init : ArgsLoaded (by dsimp [predRegs];omega) args (RegisterMap.gather ι' u) := by
    intro i
    have rd (j : Fin K) : u.reg (high j) = f j := Banks.right_reg ..
    simpa [RegisterMap.gather,ι',rd,argXReg,argYReg,argTagReg]
      using ready f ok i
  obtain ⟨v,run,heap,_,out⟩ := predRoutine_runs P args _ init
  have go := RegisterMap.runs _ ι' u.reg run
  rw [RegisterMap.store_gather] at go
  let t := RegisterMap.store ι' u.reg v
  have base : t.base (R:=16) (K:=K) = s := by
    have eq : (t.base (R:=16) (K:=K)).reg = s.reg := by
      funext j
      refine (RegisterMap.outside ι' u.reg v.reg ?_).trans (read_low ..)
      intro a eq
      have bad := congrArg Fin.val eq
      change 16+(ι a).val = j.val at bad
      omega
    exact Store.mk.injEq .. |>.mpr ⟨eq,heap⟩
  have get : t.reg (high (ι outReg)) = .scalar (encode (decidePred P args)) :=
    (RegisterMap.inside ι' u.reg v.reg outReg).trans out
  have finish := rCopy_runs t (high (ι outReg)) (low d)
  rw [get] at finish
  have ret : (t.put (low d) (.scalar (encode (decidePred P args)))) =
      (s.put d (.scalar (encode (decidePred P args)))).extend (t.extra (R:=16) (K:=K)) := by
    rw [← base]
    generalize eq : (t.base (R:=16) (K:=K)) = a
    have et : t = a.extend (t.extra (R:=16) (K:=K)) := by rw [← eq,Store.extend_base]
    conv => lhs; arg 1; rw [et]
    have changeReg (w : Word) (g : Extra) : (a.extend g).put (low d) w = (a.put d w).extend g := by
      simp only [Store.put,Store.extend,Store.mk.injEq,and_true]
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · by_cases h : j = d <;> simp [low,h]
      have ne : Fin.natAdd 16 j ≠ low d := by
        intro he;have hv := congrArg Fin.val he;change 16+j.val = d.val at hv;omega
      rw [Function.update_of_ne ne];simp
    exact changeReg ..
  rw [ret] at finish
  have sz : t.size = s.size := congrArg Store.size base
  refine ⟨_,(Routine.seq_runs _ load (Routine.seq_runs _ go finish)).mono le_rfl ?_⟩
  change max s.size (max s.size t.size) ≤ s.size
  simp [sz]

end Machine
end DCH.Unified.Merger.MergerInit
