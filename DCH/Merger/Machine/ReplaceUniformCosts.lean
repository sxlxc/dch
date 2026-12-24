module

public import DCH.Merger.Machine.ReplaceUniformMeter
import Mathlib.Tactic

/-! Select each bounded credit once at the fixed online scale. The measured relation keeps every projection from the underlying execution and adds exactly the time supplied by the same manager's run. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
open Filter
open Specialized (Setting)
open scoped Classical

local notation "arena_" => (Ultrafilter.toFilter (Scale.filter Online.scale))

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point}
  {w : State Online.scale} {out : CallResult (State Online.scale)} {loc : LocatorTable} {M : Meter}

theorem fixed_count (bound : ℕ) (P : ℕ → Setting → Prop)
    (small : ∀ᶠ s in arena_, ∃k≤bound, P k s) :
    ∃k≤bound, ∀ᶠ s in arena_, P k s :=
  (Ultrafilter.eventually_exists_mem_iff
    (f:=Online.scale.filter) (P:=P) (Set.finite_Iic bound)).mp small

def Value (M : Meter) (w : State Online.scale) (k : ℕ) (s : Setting) :=
  ∃m : s∈w.support, M.extra s (w.view s m)=k

theorem value_exists (M : Meter) (w : State Online.scale) :
    ∃k≤M.rate*w.volume, ∀ᶠ s in arena_, Value M w k s := by
  refine fixed_count _ (Value M w) ?_
  have exists_ : ∀ᶠ s in arena_, s∈w.support := w.large
  filter_upwards [exists_] with s m
  exact ⟨_,(M.cap s (w.view s m)).trans
    (Nat.mul_le_mul_left _ (w.uniform s m).2.1.le),m,rfl⟩

def extra (M : Meter) (w : State Online.scale) : ℕ := (value_exists M w).choose

theorem extra_bound (M : Meter) (w : State Online.scale) :
    extra M w≤M.rate*w.volume := (value_exists M w).choose_spec.1

theorem extra_eq (M : Meter) (w : State Online.scale) :
    ∀ᶠ s in arena_, Value M w (extra M w) s := (value_exists M w).choose_spec.2

def potential (M : Meter) (w : State Online.scale) := w.credit+extra M w

def rate (M : Meter) := Specialized.rate+M.rate*Specialized.rate+2*M.rate

theorem rate_le (M : Meter) : Specialized.rate≤rate M :=
  (Nat.le_add_right Specialized.rate (M.rate*Specialized.rate)).trans (Nat.le_add_right _ (2*M.rate))

/-- Both parts of the clock refer to the same raw result, with the same
manager before the edit and the same manager at return. -/
def Measured (M : Meter) (w : State Online.scale) (d : Bool) (id : ℕ) (L : List Point)
    (k : ℕ) : Relation := fun s r =>
  L.toFinset⊆s.domain ∧ ∃m : s∈w.support,
    (Specialized.ops s).replace (w.view s m) d id L r ∧ M.added s (w.view s m) d id L r k

def charge (r : CallResult (State Online.scale)) (k : ℕ) : CallResult (State Online.scale) :=
  {r with time:=r.time+k,peak:=r.peak+k}

def ops (M : Meter) : Operations (State Online.scale) where
  create := (Symbolic.ops Online.scale).create
  replace w d id L out := ∃r k, Runs (Measured M w d id L k) r ∧ out=charge r k
  space := (Symbolic.ops Online.scale).space
  read := (Symbolic.ops Online.scale).read

theorem forget {k id : ℕ} (exec : Runs (Measured M w d id L k) out) :
    (Symbolic.ops Online.scale).replace w d id L out := by
  intro s m
  obtain ⟨fresh,n,call,_⟩ := exec s m
  exact ⟨fresh,n,call⟩

theorem measured {k : ℕ} (ready : Rep w I loc) (edit : LegalReplace I d p L)
    (exec : Runs (Measured M w d (loc.locate p) L k) out) :
    k+extra M out.state≤extra M w+M.rate*(1+L.length+out.output.length) := by
  have both := (extra_eq M w).and (extra_eq M out.state)
  obtain ⟨s,⟨⟨n,before⟩,m,after⟩,good⟩ := (both.and (M.calls I d p L ready.legal edit)).exists
  obtain ⟨fresh,_,call,added⟩ := exec s m
  obtain ⟨domain,rep⟩ := ready.members s n
  rw [←before,←after]
  exact (good _ _ _ domain (fits domain fresh) rep call).2 k added

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
