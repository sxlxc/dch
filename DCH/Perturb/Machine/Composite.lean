module

public import DCH.Perturb.Machine.Signs
import Mathlib.Tactic

/-! Compute each required sign from records, then run a final expression
with those signs as its scalar parameters. This realizes absolute values of
symbolic numerators without division or an instruction-level sign oracle. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical.Template.Workspace
open PointerMachine Filter
open scoped Classical

def finalBinds (b : Fin (arity P)→Binding A F) : Fin (arity P)→Binding (A+P) F :=
  Fin.addCases (fun i => raw A P b (xField i))
    (Fin.addCases (fun i => raw A P b (yField i)) (Fin.addCases (fun i => raw A P b (powerField i)) (fun i => .arg (Fin.natAdd A i))))

def extent (g : Fin P→Form P) (last : Form P) := max last.file (Finset.univ.sup fun i => (g i).file)
theorem fits (g : Fin P→Form P) (last : Form P) (i : Fin P) : (g i).file≤extent g last :=
  (Finset.le_sup (f:=fun j => (g j).file) (Finset.mem_univ i)).trans (le_max_right ..)

def composite (g : Fin P→Form P) (last : Form P) (b : Fin (arity P)→Binding A F) :
    Routine (extent g last+(A+P)) F := Routine.seq (output _ _ ((one_lt last).trans_le (le_max_left ..)))
      (collect g b (fits g last) (List.finRange P)) (code last (finalBinds b) (le_max_left ..))

def compositeClock (g : Fin P→Form P) (last : Form P) (b : Fin (arity P)→Binding A F) :=
  collectClock g b (List.finRange P)+1+last.recordClock (finalBinds b)

def calculated (g : Fin P→Form P) (r : Operands P) (tag : Point→ℕ) : Operands P :=
  {r with scalar := fun i => encode (order (g i) r tag)}

theorem composite_run (g : Fin P→Form P) (last : Form P) (b : Fin (arity P)→Binding A F) (r : Operands P) (tag : Point→ℕ)
    (ex : ∀ i,r.power i=serialExponent 3 (tag (r.point i))) (s : Store (extent g last+(A+P)) F)
    (read : ∀ i,(b i).value (external s) s.heap=some (.scalar (r.values i))) :
    ∃ t o, (composite g last b).Runs s t (compositeClock g last b) s.size ∧ t.heap=s.heap ∧ external t=external s ∧
      t.reg (output _ _ ((one_lt last).trans_le (le_max_left ..)))=.scalar (encode o) ∧
      ∀ᶠ η in PositiveLimit, HasSign o (((last.instantiate (calculated g r tag)).poly tag).eval η) := by
  obtain ⟨u,prep,he,ext,signs⟩ := collect_run g b r tag ex (fits g last) (List.finRange P) s read
  have orig (i) : (raw A P b i).value u.extra u.heap=some (.scalar (r.values i)) := by
    rw [raw,names_value,he]
    change (b i).value (external u) _=_
    rw [ext];exact read i
  have valid (i) : (finalBinds b i).value u.extra u.heap=some (.scalar ((calculated g r tag).values i)) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [finalBinds,calculated,Operands.values,xField] using orig (xField j)
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa [finalBinds,calculated,Operands.values,yField] using orig (yField k)
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · simpa [finalBinds,calculated,Operands.values,powerField] using orig (powerField k)
        · simp only [finalBinds,Fin.addCases_right,Operands.values,Binding.value,Option.some.injEq,calculated]
          exact signs k (List.mem_finRange k)
  obtain ⟨t,o,run,ht,args,ans,correct⟩ := executes last (calculated g r tag) tag ex _ (le_max_left ..) u valid
  have sz : u.size=s.size := by simp [Store.size,he]
  refine ⟨t,o,?_,ht.trans he,funext (fun i => (congrFun args (Fin.castAdd P i)).trans (congrFun ext i)),ans,correct⟩
  exact (Routine.seq_runs (output _ _ ((one_lt last).trans_le (le_max_left ..))) prep run).mono le_rfl (max_le le_rfl sz.le)

end DCH.Perturb.Sparse.Physical.Template.Workspace
