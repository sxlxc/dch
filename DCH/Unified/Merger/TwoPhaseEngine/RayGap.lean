module
public import DCH.Unified.Merger.TwoPhaseEngine.RaySurface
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

variable {a b : Loc} {k : Cut}

theorem Profile.gap (p : Profile x sd τ T G) (pin : PinnedLane x f sd)
    (edge : Adjacent (ClippedChain T G) (a.eval τ) (b.eval τ)) (mv : v ∈ x.lane sd)
    (gap : (v.eval τ).1 ∈ Set.Ioo (a.eval τ).1 (b.eval τ).1) :
    ∃ k ∈ x.cuts sd, v.shortcut = some k.addr ∧ sample x sd back v = outerTip back k ∧
      k.left.eval τ = a.eval τ ∧ k.right.eval τ = b.eval τ := by
  rcases p.project (back:=back) pin mv with ⟨no,_⟩|⟨k,mk,own,tip,lo,hi⟩
  · exact (gap.2.not_ge (edge.2.2.2 _ ((p.clear _ mv).mpr no) gap.1)).elim
  have arc := (p.cuts _ mk).1
  refine ⟨_,mk,own,tip,upperVertex_x_injective (p.raw arc.1) (p.raw edge.1) ?_,
    upperVertex_x_injective (p.raw arc.2.1) (p.raw edge.2.1) ?_⟩
  · exact le_antisymm (le_of_not_gt fun bad => (lo.trans gap.2).not_ge (edge.2.2.2 _ arc.1 bad))
      (le_of_not_gt fun bad => (gap.1.trans hi).not_ge (arc.2.2.2 _ edge.1 bad))
  exact le_antisymm (arc.2.2.2 _ edge.2.1 (lo.trans gap.2)) (edge.2.2.2 _ arc.2.1 (gap.1.trans hi))

theorem Directed.cover (walk : Directed x sd back v u) (pin : PinnedLane x f sd) (clearRows : PinnedLane.Explicit x f sd)
    (mk : k ∈ x.cuts sd) (own : v.shortcut = some k.addr) :
    Covered x sd f (full j) back k v.addr u := by
  have pair := walk.pair
  refine ⟨mk,pin.pins,by simp [full],?_⟩
  cases back
  · obtain ⟨_,pre,tail,eq⟩ := pair
    obtain ⟨_,rd,next,_,_,addr⟩ := pin.links _ _ _ eq
    have addr := clearRows.exact walk.mem.1 rd addr
    rw [own] at addr
    exact ⟨_,rd,addr,next⟩
  obtain ⟨_,pre,tail,eq⟩ := pair
  obtain ⟨_,rd,_,_,prev,addr⟩ := pin.links (pre++[u]) v tail (by simpa using eq)
  have addr := clearRows.exact walk.mem.1 rd addr
  rw [own] at addr
  exact ⟨_,rd,addr,by simpa [DisjointCoreTwoPhase.link,last,DCH.Unified.JoinDelete.optPtr] using prev⟩

def Origin (x : Data) (sd back : Bool) (τ : Params) (a b : Loc) (cur : Word) (vs : List Loc) :=
  let tip := if back then a else b
  ∃ pre v us, ColumnRay.order back (x.lane sd) = pre ++ v :: tip :: us ∧
    ColumnRay.order back vs = tip :: us ∧
      ((v = (if back then b else a) ∧ cur = .ptr tip.addr) ∨
        ((v.eval τ).1 ∈ Set.Ioo (a.eval τ).1 (b.eval τ).1 ∧ cur = .ptr v.addr))

end DCH.Unified.Merger.TwoPhaseEngine.Wing
