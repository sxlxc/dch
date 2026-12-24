module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanCharges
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


def normals : StoredBand S T H → Multiset (StoredBand S T H)
  | .normal a d u => {.normal a d u}
  | .inverted .. => 0

def closedBands (rs : List (Report S T H)) : Multiset (StoredBand S T H) :=
  (rs.map fun r => (r.1.map normals).sum).sum

/-- Each parked site has a corresponding normal cell. The list of pairs
is in the actual stack order, while the reports are in geometric order. -/
def FrontRows (τ : Params) (done out : List SiteData) (rs : List (Report S T H)) :=
  ∃ ps : List (StoredBand S T H × SiteData), out = ps.map Prod.snd ++ done ∧
    (ps.map Prod.fst : Multiset _) = closedBands rs ∧
    ∀ p ∈ ps, Matches τ p.1 p.2

variable {rs zs : List (Report S T H)} {ys : List SiteData} {z : SiteData}

theorem FrontRows.empty : FrontRows τ done done ([] : List (Report S T H)) :=
  ⟨[],rfl,by simp [closedBands],by simp⟩

theorem FrontRows.transport (rows : FrontRows τ done ys rs)
    (eq : closedBands rs = closedBands zs) : FrontRows τ done ys zs := by
  obtain ⟨ps,shape,cols,ok⟩ := rows
  exact ⟨ps,shape,cols.trans eq,ok⟩

theorem FrontRows.pause (rows : FrontRows τ (z::done) ys rs)
    {v : StoredBand S T H} (match_ : Matches τ v z)
    (eq : {v} + closedBands rs = closedBands zs) : FrontRows τ done ys zs := by
  obtain ⟨ps,shape,cols,ok⟩ := rows
  refine ⟨ps ++ [(v,z)],by simp [shape],?_,?_⟩
  · rw [List.map_append,←Multiset.coe_add,cols,←eq,add_comm]
    rfl
  intro p m
  rcases List.mem_append.mp m with m|m
  · exact ok _ m
  rw [List.mem_singleton.mp m]
  exact match_

theorem FrontRows.realized (rows : FrontRows τ [] ys rs) :
    ∃ bs : List (StoredBand S T H), (bs : Multiset _) = closedBands rs ∧ List.Forall₂ (Matches τ) bs ys := by
  obtain ⟨ps,rfl,cols,ok⟩ := rows
  refine ⟨ps.map Prod.fst,cols,?_⟩
  rw [List.append_nil]
  clear cols
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .cons (ok _ List.mem_cons_self) (ih fun _ m => ok _ (.tail _ m))

end DCH.Unified.Merger.TwoPhaseEngine.Refine
