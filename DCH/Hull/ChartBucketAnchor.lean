module

public import DCH.Machine.HeapRegion
import Mathlib.Tactic

/-! Keep the address map unchanged across a native page call, even
when the caller holds disjoint ancestors interleaved with the page's
own rows. An unreferenced live record above the suspended ancestors
makes both allocators choose the same address at every instruction. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.HeapFrame.Anchor
open FingerTree.Code.Flow
open scoped Classical

abbrev Together {F : ℕ} (h frame out : Rows F) :=
  Embeds (Function.Embedding.refl ℕ) frame h out

def Free {α : Type} (a : ℕ) (r : α → Word) := ∀i,r i≠.ptr a
structure Held (a : ℕ) (h : Rows F) : Prop where
  live : a∈h.keys
  free : ∀j r,h.lookup j=some r → Free a r

variable {a : ℕ} {M : PointerMachine}
variable {h frame out : Rows F}

theorem Free.update {α : Type} [DecidableEq α] {r : α→Word} (hold : Free a r)
    (j) {w} (safe : w≠.ptr a) : Free a (Function.update r j w) := by
  intro i
  by_cases eq : i=j
  · simpa only [eq,Function.update_self] using safe
  · rw [Function.update_of_ne eq];exact hold i

theorem Held.insert (old : Held a h) (j) {r} (safe : Free a r) : Held a (h.insert j r) := by
  constructor
  · simpa [Finmap.mem_keys] using Or.inr (a:=a=j) old.live
  intro i p rd
  by_cases eq : i=j
  · subst i
    simp at rd
    exact rd ▸ safe
  · rw [Finmap.lookup_insert_of_ne _ eq] at rd
    exact old.free _ _ rd

theorem Held.erase (old : Held a h) {j} (avoid : j≠a) : Held a (h.erase j) := by
  constructor
  · rw [Finmap.keys_erase];exact Finset.mem_erase.mpr ⟨Ne.symm avoid,old.live⟩
  intro i r rd
  by_cases eq : i=j
  · subst i;simp at rd
  · rw [Finmap.lookup_erase_ne eq] at rd
    exact old.free _ _ rd

structure Safe (a : ℕ) (s : M.State) : Prop where
  reg : Free a s.reg
  heap : Held a s.heap

theorem step {s t : M.State} (old : Safe a s) (run : M.step s=some t) : Safe a t := by
  cases op : M.code s.pc with
  | halt => simp [PointerMachine.step,op] at run
  | clear dst next | constant value dst next =>
    simp [PointerMachine.step,op] at run;subst t
    exact ⟨old.reg.update dst (by simp),old.heap⟩
  | copy src dst next =>
    simp [PointerMachine.step,op] at run;subst t
    exact ⟨old.reg.update dst (old.reg src),old.heap⟩
  | arithmetic ar x y dst k =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [PointerMachine.step,op,hx,hy] at run
    subst t
    exact ⟨old.reg.update dst (by simp),old.heap⟩
  | equal x y yes no =>
    simp [PointerMachine.step,op] at run;subst t
    exact ⟨old.reg,old.heap⟩
  | less x y yes no =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [PointerMachine.step,op,hx,hy] at run
    subst t
    exact ⟨old.reg,old.heap⟩
  | alloc dst next =>
    have diff : s.fresh≠a := fun eq => fresh_not_mem s (eq ▸ old.heap.live)
    simp [PointerMachine.step,op] at run;subst t
    exact ⟨old.reg.update dst (by simp [diff]),old.heap.insert _ (by intro i;simp)⟩
  | release ptr next =>
    cases hp : s.reg ptr with
    | nil | scalar _ => simp [PointerMachine.step,op,hp] at run
    | ptr j =>
      by_cases live : j∈s.heap
      · have avoid : j≠a := fun eq => old.reg ptr (hp.trans (congrArg Word.ptr eq))
        simp [PointerMachine.step,op,hp,live] at run;subst t
        exact ⟨old.reg,old.heap.erase avoid⟩
      · simp [PointerMachine.step,op,hp,live] at run
  | read ptr f dst next | write ptr f src next =>
    cases hp : s.reg ptr with
    | nil | scalar _ => simp [PointerMachine.step,op,hp] at run
    | ptr j =>
      cases rd : s.heap.lookup j with
      | none => simp [PointerMachine.step,op,hp,rd] at run
      | some r =>
        simp [PointerMachine.step,op,hp,rd] at run;subst t
        first
        | exact ⟨old.reg.update _ (old.heap.free _ _ rd f),old.heap⟩
        | exact ⟨old.reg,old.heap.insert j ((old.heap.free _ _ rd).update f (old.reg _))⟩

@[simp] theorem word_refl (w : Word) : word (Function.Embedding.refl ℕ) w=w := by
  cases w <;> rfl

@[simp] theorem row_refl {α : Type} (r : α→Word) : row (Function.Embedding.refl ℕ) r=r := by
  funext j;simp

theorem keys (p : Together h frame out) : out.keys=frame.keys∪h.keys := by
  rw [p.keys];rw [show (Function.Embedding.refl ℕ : ℕ→ℕ)=id by rfl,Finset.image_id]

theorem fresh (p : Together h frame out) (alive : a∈h.keys)
    (high : ∀j∈frame.keys,j<a) : out.keys.sup Nat.succ=h.keys.sup Nat.succ := by
  rw [keys p,Finset.sup_union]
  apply sup_eq_right.mpr
  exact Finset.sup_le (fun j mem => le_trans (show j.succ≤a.succ from Nat.succ_le_succ (high _ mem).le)
    (Finset.le_sup (f:=Nat.succ) alive))

def state (s : M.State) (out : Rows M.fields) : M.State := ⟨s.pc,s.reg,out⟩

theorem trace {s t : M.State} {k p} {frame out : Rows M.fields} (run : Trace M s t k p)
    (high : ∀j∈frame.keys,j<a) (mem : Safe a s) (old : Together s.heap frame out) :
    ∃heap,Trace M (state s out) (state t heap) k (p+frame.keys.card) ∧
      Together t.heap frame heap ∧ Safe a t := by
  induction run generalizing out with
  | refl u => exact ⟨out,old.card ▸ Trace.refl _,old,mem⟩
  | @step u v _ k p run _ ih =>
    have eq : Compatible (Function.Embedding.refl ℕ) u (atHeap (Function.Embedding.refl ℕ) u out) :=
      fun _ _ _ => (fresh old mem.heap.live high).symm
    obtain ⟨next,st,after⟩ := one run old eq
    have steq : M.step (state u out)=some (state v next) := by simpa [state,atHeap] using st
    obtain ⟨heap,tail,final,safe⟩ := ih (step mem run) after
    have together := Trace.step steq tail
    refine ⟨heap,?_,final,safe⟩
    simpa only [state,old.card,show max (u.heap.keys.card+frame.keys.card) (p+frame.keys.card)=
        max u.heap.keys.card p+frame.keys.card by omega] using together
  | weaken _ ht hp ih =>
    obtain ⟨heap,exec,done,safe⟩ := ih mem old
    exact ⟨heap,exec.weaken ht (Nat.add_le_add_right hp _),done,safe⟩

theorem runs {P : Routine R F} {s t : Store R F} {k p} (run : P.Runs s t k p)
    (high : ∀j∈frame.keys,j<a) (reg : Free a s.reg) (heap : Held a s.heap)
    (old : Together s.heap frame out) :
    ∃q,P.Runs ⟨s.reg,out⟩ ⟨t.reg,q⟩ k (p+frame.keys.card) ∧
      Together t.heap frame q ∧ Free a t.reg ∧ Held a t.heap := by
  obtain ⟨last,halt,exec⟩ := run
  obtain ⟨q,run,ok,safe⟩ := trace exec high ⟨reg,heap⟩ old
  exact ⟨q,⟨last,halt,run⟩,ok,safe.reg,safe.heap⟩

end DCH.PointerMachine.HeapFrame.Anchor
