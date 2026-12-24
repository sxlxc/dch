module

public import DCH.Perturb.Machine.Workspace
import Mathlib.Tactic

/-! Run a finite family of sign tests on one shared workspace and store
the resulting scalars. Later predicates may use these signs as real
operands, for example to compare two normalized separator keys. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical.Template.Workspace
open PointerMachine Filter
open scoped Classical

def BindingNames (f : Fin A→Fin K) : Binding A F → Binding K F
  | .arg i => .arg (f i)
  | .const v => .const v
  | .field b j => .field (BindingNames f b) j

theorem names_value (b : Binding A F) (f : Fin A→Fin K) (ws : Fin K→Word) (h) :
    (BindingNames f b).value ws h=b.value (ws ∘ f) h := by induction b <;> simp_all [BindingNames,Binding.value]

def order (E : Form P) (r : Operands P) (tag : Point→ℕ) :=
  ((E.instantiate r).compare (fun p => serialExponent 3 (tag p))).ret

theorem order_spec (E : Form P) (r : Operands P) (tag : Point→ℕ) :
    ∀ᶠ η in PositiveLimit, HasSign (order E r tag) (((E.instantiate r).poly tag).eval η) := ((E.instantiate r).compare_spec tag).2

theorem sign_unique {o p : Ordering} {f : ℝ→ℝ} (ho : ∀ᶠ η in PositiveLimit, HasSign o (f η))
    (hp : ∀ᶠ η in PositiveLimit, HasSign p (f η)) : o=p := by
  obtain ⟨η,lo,lp⟩ := (ho.and hp).exists
  cases o <;> cases p <;> simp_all [HasSign] <;> linarith

def raw (A P : ℕ) (b : Fin (arity P) → Binding A F) (i : Fin (arity P)) := BindingNames (Fin.castAdd P) (b i)
def external (s : Store (B+(A+P)) F) (i : Fin A) := s.extra (Fin.castAdd P i)
def saved (B A : ℕ) (j : Fin P) := Fin.natAdd B (Fin.natAdd A j)

def collect (g : Fin P→Form P) (binds : Fin (arity P)→Binding A F) {B : ℕ} (space : ∀ i,(g i).file≤B) :
    List (Fin P) → Routine (B+(A+P)) F
  | [] => Routine.skip _ _
  | j::xs =>
    let out := output B (A+P) ((one_lt (g j)).trans_le (space j))
    Routine.seq out (collect g binds space xs) (Routine.seq out (code (g j) (raw A P binds) (space j))
      ((Assignment.copy out (saved B A j)).routine F))

def collectClock (g : Fin P→Form P) (binds : Fin (arity P)→Binding A F) : List (Fin P) → ℕ
  | [] => 0
  | j::xs => collectClock g binds xs+1+((g j).recordClock (raw A P binds)+1+1)

theorem collect_run (g : Fin P→Form P) (binds : Fin (arity P)→Binding A F) (r : Operands P) (tag : Point→ℕ)
    (ex : ∀ i,r.power i=serialExponent 3 (tag (r.point i))) (space : ∀ i,(g i).file≤B) (xs : List (Fin P))
    (s : Store (B+(A+P)) F) (read : ∀ i,(binds i).value (external s) s.heap=some (.scalar (r.values i))) :
    ∃ t, (collect g binds space xs).Runs s t (collectClock g binds xs) s.size ∧ t.heap=s.heap ∧
      external t=external s ∧ ∀ j∈xs, t.reg (saved B A j)=.scalar (encode (order (g j) r tag)) := by
  induction xs with
  | nil => exact ⟨s,Routine.skip_runs _,rfl,rfl,by simp⟩
  | cons j xs ih =>
    obtain ⟨u,prep,he,ext,kept⟩ := ih
    have valid (i) : (raw A P binds i).value u.extra u.heap=some (.scalar (r.values i)) := by
      rw [raw,names_value,he]
      change (binds i).value (external u) s.heap=_
      rw [ext];exact read i
    obtain ⟨v,o,test,hv,regs,ans,correct⟩ := executes (g j) r tag ex _ (space j) u valid
    obtain rfl := sign_unique ((g j |> order_spec) r tag) correct
    let out := output B (A+P) ((one_lt (g j)).trans_le (space j))
    let t := v.put (saved B A j) (.scalar (encode (order (g j) r tag)))
    have copy : (Assignment.copy out (saved B A j)).eval v=some t := by simp [out,Assignment.eval,ans,t]
    have run := Routine.seq_runs out prep (Routine.seq_runs out test (Assignment.runs copy))
    have us : u.size=s.size := by simp [Store.size,he]
    have vs : v.size=s.size := by simp [Store.size,hv,he]
    refine ⟨t,?_,hv.trans he,?_,?_⟩
    · simpa only [us,vs,max_self,collect,collectClock,out] using run
    · funext i
      have ne : Fin.natAdd B (Fin.castAdd P i)≠saved B A j := by
        intro eq;have h := congrArg Fin.val eq;simp [saved] at h;omega
      exact (Function.update_of_ne ne ..).trans ((congrFun regs (Fin.castAdd P i)).trans (congrFun ext i))
    · intro k m
      by_cases eq : k=j
      · subst k;simp [t,Store.put]
      · have ne : saved B A k≠saved B A j := fun a => eq (Fin.ext (by have e := congrArg Fin.val a;simpa [saved] using e))
        exact (Function.update_of_ne ne ..).trans ((congrFun regs (Fin.natAdd A k)).trans (kept k ((List.mem_cons.mp m).resolve_left eq)))

end DCH.Perturb.Sparse.Physical.Template.Workspace
