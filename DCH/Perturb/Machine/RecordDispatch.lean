module

public import DCH.Perturb.Machine.RecordCuts
public import DCH.Perturb.Machine.Dispatch
import Mathlib.Tactic

/-! A single bounded-register entry for all historical key constructors.
Six ordinary stored tags identify the two cut kinds and the four underlying
leaf kinds. Only the finite pointer paths and physical field layout are
fixed by the caller. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.Physical.Entry
open PointerMachine Perturb Perturb.Sparse.Physical.Template
open Perturb.Sparse.Physical.Template.Workspace Perturb.Sparse.Physical.Template.Dispatch
open scoped Classical

def tag : Key→Fin 4 | .zero => 0 | .bottom => 1 | .top => 2 | .crossing .. => 3
def cutTag : Cut→Fin 4 | .key _ => 0 | .separator .. => 1
def mode (a b : Cut) : Mode := Fin.addCases (m:=4) (n:=2) (motive:=fun _ => Fin 4) (fun i => tag (leaves a b i)) ![cutTag a,cutTag b]

def kind (i : Fin 4) (v : Fin 4) : Keys.Kind 8 :=
  if v=0 then .zero else if v=1 then .bottom else if v=2 then .top else .crossing (Fin.castAdd 4 i) (Fin.natAdd 4 i)
def inputs (m : Mode) : Fin 8→Keys.Kind 8 := Fin.addCases (m:=4) (n:=4) (motive:=fun _ => Keys.Kind 8)
  (fun j => kind j (m (Fin.castAdd 2 j))) (fun _ => .zero)
def lhs (m : Mode) : Keys.Cut 8 := if m 4=0 then .key 0 else .separator 0 1
def rhs (m : Mode) : Keys.Cut 8 := if m 5=0 then .key 2 else .separator 2 3

theorem decode (a b : Cut) :
    inputs (mode a b)=kinds a b ∧ lhs (mode a b)=which 0 1 a ∧ rhs (mode a b)=which 2 3 b := by
  refine ⟨?_,?_,?_⟩
  · funext j
    refine Fin.addCases (m:=4) (n:=4) (motive:=fun j => inputs (mode a b) j=kinds a b j) (fun i => ?_) (fun i => ?_) j
    · simp only [inputs,kinds,mode,Fin.addCases_left]
      cases leaves a b i <;> rfl
    · simp only [inputs,kinds,Fin.addCases_right]
  · cases a <;> rfl
  · cases b <;> rfl

def rawTests (m : Mode) := Keys.pretests (inputs m)
def finalTest (m : Mode) := Keys.predicate (inputs m) (lhs m) (rhs m)
def cells (m : Mode) := extent (rawTests m) (finalTest m)
theorem bank_exists : ∃ B : ℕ, 8≤B ∧ ∀ m,cells m≤B :=
  ⟨max 8 (Finset.univ.sup cells),le_max_left ..,fun m =>
    (Finset.le_sup (f:=cells) (Finset.mem_univ m)).trans (le_max_right ..)⟩
def bank := Classical.choose bank_exists
theorem fits (m : Mode) : cells m≤bank := (Classical.choose_spec bank_exists).2 m
theorem minimum : 8≤bank := (Classical.choose_spec bank_exists).1

abbrev Mem (A F : ℕ) := PointerMachine.Store (bank+(A+8)) F
def work (A : ℕ) (r : Fin 8) : Fin (bank+(A+8)) := Fin.castAdd _ (Fin.castLE minimum r)
def src (i : Fin A) : Fin (bank+(A+8)) := Fin.natAdd bank (Fin.castAdd 8 i)
def body (paths : Mode→Fin (arity 8)→Binding A F) (m : Mode) : Routine (bank+(A+8)) F :=
  RegisterMap.program (composite (rawTests m) (finalTest m) (paths m)) (layout (fits m) (A+8))
def allModes : List Mode := Finset.univ.toList

def routine (tags : Fin 6→Binding A F) (paths : Mode→Fin (arity 8)→Binding A F) :=
  search tags src (work A 2) (work A 3) (body paths) allModes
def clock (tags : Fin 6→Binding A F) (paths : Mode→Fin (arity 8)→Binding A F) :=
  overhead tags src (work A 2) (work A 3) allModes+
    Finset.univ.sup (fun m => compositeClock (rawTests m) (finalTest m) (paths m))

private theorem src_ne (i : Fin A) (r : Fin 8) : src i ≠ work A r := by
  intro h;have e := congrArg Fin.val h
  change bank+i.val=r.val at e
  have lt := r.isLt
  exact (lt_of_lt_of_le lt (minimum.trans (Nat.le_add_right bank i.val))).ne e.symm

private theorem output_position {n : ℕ} (h : n≤bank) (small : 1<n) (A : ℕ) :
    work A 1=layout h (A+8) (output n (A+8) small) := by
  unfold output work
  rw [layout_in]
  apply Fin.ext
  rfl

private theorem kindsBound (c : Cut) : c.logical.Bounded 3 := by
  cases c with | key k => exact k.logical.bound | separator a b => exact ⟨a.logical.bound,b.logical.bound⟩

/-- For every pair of actual record keys this same routine reads the
constructor tags, follows the corresponding stored paths, and returns the
hierarchy's ordering. The bound and instruction text are uniform. -/
theorem comparator (tags : Fin 6→Binding A F) (paths : Mode→Fin (arity 8)→Binding A F)
    (a b : Cut) (fallback : Row) (name : Point→ℕ) (fb : fallback.Valid name)
    (va : ∀ r∈a.origin,r.Valid name) (vb : ∀ r∈b.origin,r.Valid name) (s : Mem A F)
    (labels : ∀ i,(tags i).value (external s) s.heap=some (.scalar (mode a b i).val))
    (ready : ∀ i,(paths (mode a b) i).value (external s) s.heap=some (.scalar ((operands a b fallback).values i))) :
    ∃ t,(routine tags paths).Runs s t (clock tags paths) s.size ∧ t.heap=s.heap ∧ external t=external s ∧
      t.reg (work A 1)=.scalar (Perturb.Sparse.Physical.encode (evaluate a b).ret) := by
  let m := mode a b
  let good := fun t : Mem A F => t.heap=s.heap ∧ external t=external s ∧
      t.reg (work A 1)=.scalar (Perturb.Sparse.Physical.encode (evaluate a b).ret)
  let K := Finset.univ.sup (fun m => compositeClock (rawTests m) (finalTest m) (paths m))
  unfold routine clock
  apply selects tags src (work A 2) (work A 3) (by intro e;have v := congrArg Fin.val e;change (2:ℕ)=3 at v;omega)
      (fun i => ⟨src_ne i _,src_ne i _⟩) (body paths) allModes m s (by simp [allModes]) labels good K
  intro u ku
  let ι := layout (fits m) (A+8)
  let pre : PointerMachine.Store (cells m+(A+8)) F := RegisterMap.gather ι u
  have hu : external u=external s := funext fun i => ku.2 _ (src_ne i _) (src_ne i _)
  have fields : external pre=external u := by funext i;simp [pre,RegisterMap.gather,ι,external,Store.extra]
  have hpHeap : pre.heap=s.heap := by
    simp only [pre,RegisterMap.gather];exact ku.1
  have read (i) : (paths m i).value (external pre) pre.heap=some (.scalar ((operands a b fallback).values i)) := by
    rw [fields,hu,hpHeap];exact ready i
  obtain ⟨ik,il,ir⟩ := decode a b
  have vld (j) : (inputs m j).valid (operands a b fallback) := by rw [show inputs m=kinds a b from ik];exact valid ..
  obtain ⟨v,o,call,he,reg,out,answer⟩ := Keys.compare (inputs m) (lhs m) (rhs m) (operands a b fallback) name vld
    (powers_ok a b fallback name fb va vb) (paths m) pre read
  have sameL : (lhs m).logical (inputs m) (operands a b fallback) vld=a.logical := by
    simpa only [m,ik,il] using (represents a b fallback).1
  have sameR : (rhs m).logical (inputs m) (operands a b fallback) vld=b.logical := by
    simpa only [m,ik,ir] using (represents a b fallback).2
  rw [sameL,sameR] at answer
  have sign := sign_unique answer (Symbolic.compare_spec (kindsBound a) (kindsBound b) name).2
  have align := congrArg Cslib.Algorithms.Lean.TimeM.ret (test_ok name a b va vb)
  have ordered : o=(evaluate a b).ret := sign.trans (align.symm.trans (evaluate_cost a b).1.symm)
  let t := RegisterMap.store ι u.reg v
  have rb := RegisterMap.runs _ ι u.reg call
  rw [show RegisterMap.store ι u.reg pre=u from RegisterMap.store_gather ι u] at rb
  change ∃ t,(body paths m).Runs u t K u.size ∧ t.heap=s.heap ∧ external t=external s ∧ t.reg (work A 1)=_
  have newHeap : t.heap=s.heap := by
    simp only [t,RegisterMap.store];exact he.trans hpHeap
  have cap : compositeClock (rawTests m) (finalTest m) (paths m)≤K :=
    Finset.le_sup (f:=fun m => compositeClock (rawTests m) (finalTest m) (paths m)) (Finset.mem_univ m)
  have space : pre.size=u.size := by simp only [Store.size,pre,RegisterMap.gather]
  refine ⟨t,?_,newHeap,?_,?_⟩
  · unfold body
    change (RegisterMap.program (composite (rawTests m) (finalTest m) (paths m)) ι).Runs u t K u.size
    exact rb.mono cap space.le
  · funext i
    change RegisterMap.words ι u.reg v.reg (Fin.natAdd bank (Fin.castAdd 8 i))=_
    rw [←layout_arg (fits m) (A+8) (Fin.castAdd 8 i)]
    exact (RegisterMap.inside ι u.reg v.reg (Fin.natAdd (cells m) (Fin.castAdd 8 i))).trans
      (congrFun (reg.trans (fields.trans hu)) i)
  · let j := output (cells m) (A+8) ((one_lt (finalTest m)).trans_le (le_max_left ..))
    have eq : work A 1=ι j := output_position (fits m) _ A
    change RegisterMap.words ι u.reg v.reg _=_
    rw [eq]
    exact (RegisterMap.inside ι u.reg v.reg j).trans (out.trans (congrArg (fun k => Word.scalar (Perturb.Sparse.Physical.encode k)) ordered))

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.Physical.Entry
