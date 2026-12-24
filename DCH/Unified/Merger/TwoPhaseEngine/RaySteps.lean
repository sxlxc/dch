module
public import DCH.Unified.Merger.TwoPhaseEngine.RouteRecord
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Direct DisjointCoreTwoPhase.Scan
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {v u : Loc} {pre us : List Loc}

def Directed (x : Data) (sd back : Bool) (v u : Loc) :=
  ∃ pre us, ColumnRay.order back (x.lane sd) = pre ++ v :: u :: us

theorem Directed.pair (walk : Directed x sd back v u) :
    if back then x.segment sd u u v else x.segment sd v v u := by
  obtain ⟨pre,us,eq⟩ := walk
  cases back
  · exact ⟨rfl,pre,us,eq⟩
  exact ⟨rfl,us.reverse,pre.reverse,by simpa [ColumnRay.order] using congrArg List.reverse eq⟩

theorem Directed.mem (walk : Directed x sd back v u) :
    v ∈ x.lane sd ∧ u ∈ x.lane sd := by
  obtain ⟨pre,us,eq⟩ := walk
  suffices v ∈ ColumnRay.order back (x.lane sd) ∧ u ∈ ColumnRay.order back (x.lane sd) by
    cases back <;> simpa [ColumnRay.order] using this
  simp [eq]

theorem next_row (pin : PinnedLane x f sd) (clearRows : PinnedLane.Explicit x f sd)
    (eq : ColumnRay.order back (x.lane sd) = pre ++ v :: u :: us) :
    ∃ row, f.lookup u.addr = some row ∧ row 2 = .ptr u.cache ∧
      row 7 = DCH.Unified.JoinDelete.optPtr u.shortcut ∧
      row (if back then 1 else 3) = .ptr v.addr ∧
      row (DisjointCoreTwoPhase.link back) = first us := by
  have mu := Directed.mem (x:=x) (sd:=sd) (back:=back) (u:=u) (v:=v) ⟨_,_,eq⟩
  cases back
  · obtain ⟨_,rd,n,p,a,o⟩ := pin.links (pre ++ [v]) u us (by simpa [ColumnRay.order] using eq)
    exact ⟨_,rd,p,clearRows.exact mu.2 rd o,by simpa [last,DCH.Unified.JoinDelete.optPtr] using a,n⟩
  obtain ⟨_,rd,n,p,a,o⟩ := pin.links us.reverse u (v::pre.reverse)
    (by simpa [ColumnRay.order] using congrArg List.reverse eq)
  refine ⟨_,rd,p,clearRows.exact mu.2 rd o,n,?_⟩
  rw [show DisjointCoreTwoPhase.link true = 3 from rfl,a]
  cases us <;> simp [last,first,front,DCH.Unified.JoinDelete.optPtr]

theorem step_path (pin : PinnedLane x f sd) (clearRows : PinnedLane.Explicit x f sd)
    (eq : ColumnRay.order back (x.lane sd) = pre ++ v :: us) :
    DisjointCoreTwoPhase.Path f back .nil (first us) (points x sd back us) := by
  induction us generalizing pre v with
  | nil => exact .done
  | cons u us ih =>
    obtain ⟨row,read,cache,own,_,link⟩ := next_row pin clearRows eq
    have pair : Directed x sd back v u := ⟨_,_,eq⟩
    obtain ⟨pay,tag⟩ := pin.payload pair.mem.2 cache own back
    exact .step (by simp) read pay tag (by rw [link];exact ih (pre:=pre++[v]) (v:=u) (by simpa using eq))

def Stops (x : Data) (sd back : Bool) (d : Line) (v u : Loc) :=
  Directed x sd back v u ∧ side d (sample x sd back u) = false

def IsEnd (x : Data) (sd back : Bool) (u : Loc) :=
  ∃ pre, ColumnRay.order back (x.lane sd) = pre ++ [u]

end DCH.Unified.Merger.TwoPhaseEngine.Wing
