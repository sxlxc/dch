module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanRound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)
open GuardWindowBridge Schedule
variable {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}

abbrev Report (S T : Finset Point) (H : Finset Shortcut) :=
  List (StoredBand S T H) × List (PhaseEvent S T H)

def Reports (W : EdgeWindows S (discretize T H)) (js : List (Job S T H))
    (ys : List (Report S T H)) :=
  js.Forall₂ (fun j y => CellTrace W j.a j.d j.state y.1 y.2) ys

def decisions (ys : List (Report S T H)) := (ys.map (fun y => y.2.length)).sum


def columns : PhaseEvent S T H → Multiset ℝ
  | .selected .. => 0
  | .inverted _ _ _ e f => {e.point.1} + {f.point.1}

def reportColumns (rs : List (Report S T H)) : Multiset ℝ :=
  (rs.map fun r => (r.2.map columns).sum).sum

/-- The actual prefix of the physical log represents all equality crossings.
Multiplicities are retained, and every new divider has a nonzero denominator. -/
def Emissions (τ : Params) (events later : List Event) (rs : List (Report S T H)) :=
  ∃ fresh, later = fresh ++ events ∧ (∀ d ∈ fresh, d.query.z.denomNeZero τ) ∧
    ((fresh.map fun d => d.query.z.evalX τ : List ℝ) : Multiset ℝ) = reportColumns rs

theorem Emissions.empty : Emissions τ events events ([] : List (Report S T H)) :=
  ⟨[],rfl,by simp,by simp [reportColumns]⟩

variable {a b : Event} {later : List Event} {rs zs : List (Report S T H)}

theorem Emissions.transport (ok : Emissions τ events later rs)
    (eq : reportColumns rs = reportColumns zs) : Emissions τ events later zs := by
  obtain ⟨fresh,ev,den,cols⟩ := ok
  exact ⟨fresh,ev,den,cols.trans eq⟩

theorem Emissions.pair (ok : Emissions τ (b::a::events) later rs)
    {u v : ℝ} (left : a.query.z.denomNeZero τ ∧ a.query.z.evalX τ = u)
    (right : b.query.z.denomNeZero τ ∧ b.query.z.evalX τ = v)
    (eq : reportColumns rs + {u} + {v} = reportColumns zs) : Emissions τ events later zs := by
  obtain ⟨fresh,ev,den,cols⟩ := ok
  refine ⟨fresh ++ [b,a],by simp [ev],?_,?_⟩
  · intro d m
    rcases List.mem_append.mp m with m|m
    · exact den _ m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact right.1
    exact left.1
  rw [List.map_append,←Multiset.coe_add,cols,←eq]
  simp only [List.map_cons,List.map_nil,left.2,right.2,←Multiset.cons_coe,Multiset.coe_nil]
  simp only [←Multiset.singleton_add,add_zero]
  ac_rfl

end DCH.Unified.Merger.TwoPhaseEngine.Refine
