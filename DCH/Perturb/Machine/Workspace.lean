module

public import DCH.Perturb.Machine.RecordOperands
public import DCH.Machine.RegisterMap
import Mathlib.Tactic

/-! Put several different fixed-width symbolic calls on the same register
file. All calls use the same argument positions, the same result position,
and the same caller heap. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical.Template.Workspace
open PointerMachine Filter

def address (h : n≤B) (A : ℕ) : Fin (n+A) → Fin (B+A) :=
  Fin.addCases (fun i => Fin.castAdd A (Fin.castLE h i)) (Fin.natAdd B)

def layout (h : n≤B) (A : ℕ) : Fin (n+A) ↪ Fin (B+A) where
  toFun := address h A
  inj' := by
    intro i j
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) j <;>
      intro eq <;> have e := congrArg Fin.val eq <;> simp [address] at e ⊢ <;>
      first | exact Fin.ext e | omega

@[simp] theorem layout_in (h : n≤B) (A : ℕ) (i : Fin n) :
    layout h A (Fin.castAdd A i)=Fin.castAdd A (Fin.castLE h i) := by simp [layout,address]
@[simp] theorem layout_arg (h : n≤B) (A : ℕ) (i : Fin A) :
    layout h A (Fin.natAdd n i)=Fin.natAdd B i := by simp [layout,address]

def output (B A : ℕ) (h : 1<B) : Fin (B+A) := Fin.castAdd A ⟨1,h⟩

theorem one_lt (E : Form P) : 1<E.file := by
  simp [Form.file,ScalarBank.registers,width];omega

def code (E : Form P) (b : Fin (arity P)→ Binding A F) (h : E.file≤B) :=
  RegisterMap.program (E.fromRecords b) (layout h A)

theorem executes (E : Form P) (r : Operands P) (tag : Point→ℕ)
    (ex : ∀ i,r.power i=serialExponent 3 (tag (r.point i))) (binds : Fin (arity P) → Binding A F)
    (h : E.file≤B) (s : Store (B+A) F) (ok : ∀ i,(binds i).value s.extra s.heap=some (.scalar (r.values i))) :
    ∃ t o, (code E binds h).Runs s t (E.recordClock binds) s.size ∧ t.heap=s.heap ∧ t.extra=s.extra ∧
      t.reg (output B A ((one_lt E).trans_le h))=.scalar (encode o) ∧
      ∀ᶠ η in PositiveLimit, HasSign o (((E.instantiate r).poly tag).eval η) := by
  let ι := layout h A
  let u := RegisterMap.gather ι s
  have args : u.extra=s.extra := by funext i;simp [u,RegisterMap.gather,Store.extra,ι]
  have ready : E.Resolves r binds u := by intro i;rw [args];exact ok i
  obtain ⟨v,o,run,he,regs,out,correct⟩ := E.native_records r tag ex binds u ready
  let t := RegisterMap.store ι s.reg v
  have rb := RegisterMap.runs _ ι s.reg run
  rw [show RegisterMap.store ι s.reg u=s from RegisterMap.store_gather ι s] at rb
  refine ⟨t,o,rb,he,?_,?_,correct⟩
  · funext i
    change RegisterMap.words ι s.reg v.reg (Fin.natAdd B i)=s.extra i
    rw [←layout_arg h A i,RegisterMap.inside]
    exact congrFun (regs.trans args) i
  · let j := Fin.castAdd A (ScalarBank.slot (arity P) E.table.cap (tmp E.expand.length 1))
    have same : output B A ((one_lt E).trans_le h)=ι j := by apply Fin.ext;simp [j,ι,output,ScalarBank.slot,tmp]
    change RegisterMap.words ι s.reg v.reg _=_
    rw [same,RegisterMap.inside]
    exact out

end DCH.Perturb.Sparse.Physical.Template.Workspace
