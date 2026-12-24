module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanColumns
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


def measured (a : PhaseEvent S T H × Point) : ℕ :=
  match a.1 with
  | .selected _ _ _ c => 19 + classifyFee T H a.2 c.origin + normalCost c
  | .inverted _ _ v e f => 364 + classifyFee T H a.2 v.p + Contact.cost e f v.p

def reportEvents (rs : List (Report S T H)) : Multiset (PhaseEvent S T H) :=
  (rs.map fun r => (r.2 : Multiset _)).sum

/-- The variable work is billed once per actual pivot, at a physical
starting column on the original chain. A pause only pays the fixed cost. -/
def Priced (n : ℕ) (rs : List (Report S T H)) (total : ℕ) :=
  ∃ entries : List (PhaseEvent S T H × Point),
    (entries.map Prod.fst : Multiset _) = reportEvents rs ∧
    (∀ p ∈ entries, p.2 ∈ ClippedChain T ∅ ∧ p.2.1 ≤ p.1.pivot.p.1) ∧
    total = 68*n + (entries.map measured).sum

variable {rs zs : List (Report S T H)} {total : ℕ}

theorem Priced.empty : Priced 0 ([] : List (Report S T H)) 0 :=
  ⟨[],by simp [reportEvents],by simp,by simp⟩

theorem Priced.pause (pay : Priced n rs total) (eq : reportEvents rs = reportEvents zs) :
    Priced (n+1) zs (68+total) := by
  obtain ⟨es,events,starts,bill⟩ := pay
  exact ⟨es,events.trans eq,starts,by omega⟩

theorem Priced.push (pay : Priced n rs total) (e : PhaseEvent S T H)
    (mem : start ∈ ClippedChain T ∅) (le : start.1 ≤ e.pivot.p.1)
    (eq : {e} + reportEvents rs = reportEvents zs)
    (fee : cost = 68 + measured (e,start)) : Priced (n+1) zs (cost+total) := by
  obtain ⟨es,events,starts,bill⟩ := pay
  refine ⟨(e,start)::es,?_,?_,?_⟩
  · rw [List.map_cons,←Multiset.cons_coe,←Multiset.singleton_add,events]
    exact eq
  · intro p m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨mem,le⟩
    exact starts _ m
  rw [List.map_cons,List.sum_cons];omega

theorem Sight.start_column (sight : j.z.inner ≠ [] → Sight j τ g h loc start)
    (src : Source x sd τ s j w g n) (free : q.colors.Uncolored (i+1)) :
    start ∈ ClippedChain T ∅ ∧ start.1 ≤ (j.state.rows.get i free.real.2).p.1 := by
  have hi := free.real.2
  have len := congrArg List.length src.points
  simp at len
  have vis := sight (List.ne_nil_of_mem (List.getElem_mem (show i < j.z.inner.length by omega)))
  let v := j.state.rows.get i hi
  have m : v ∈ j.state.rows.items := by
    rw [show v = j.state.rows.items[i]'(by simpa using hi) from (j.state.rows.atIndex i hi).symm]
    exact List.getElem_mem ..
  have un := q.uncolored i hi free
  exact ⟨vis.mem,vis.le.trans (j.a.pivot_interior j.d v (src.rows.contained _ m) un.1 un.2).1.le⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
