module
public import DCH.Unified.Merger.TwoPhaseEngine.RayProjection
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

variable {d : Line}

theorem Stops.edge (stop : Stops x sd back d v u) (p : Profile x sd τ T G)
    (pin : PinnedLane x f sd) (sg : Accurate x sd τ d) (clear : v.shortcut = none) :
    ∃ a b, Selected x sd back u a b ∧ (u.shortcut = none → v = (if back then b else a)) ∧
      Adjacent (ClippedChain T G) (a.eval τ) (b.eval τ) ∧
      CorrectSign τ d a ∧ CorrectSign τ d b ∧
      sample x sd back u = (if back then a else b) ∧
      (if back then b else a).eval τ = v.eval τ := by
  have adj := stop.1.adjacent p
  have raw := stop.1.mem
  have near := (p.clear _ raw.1).mpr clear
  rcases p.project (back:=back) pin raw.2 with ⟨no,eq⟩ | ⟨k,mk,own,eq,lo,hi⟩
  · have far := (p.clear _ raw.2).mpr no
    have a := sg v (List.mem_map_of_mem raw.1)
    have b := sg u (List.mem_map_of_mem raw.2)
    cases back
    · exact ⟨v,u,.inl ⟨no,rfl⟩,fun _ => rfl,⟨near,far,adj.2.2.1,
        fun z mz => adj.2.2.2 _ (p.raw mz)⟩,a,b,eq,rfl⟩
    exact ⟨u,v,.inl ⟨no,rfl⟩,fun _ => rfl,⟨far,near,adj.2.2.1,
      fun z mz => adj.2.2.2 _ (p.raw mz)⟩,b,a,eq,rfl⟩
  obtain ⟨edge,l,r,_⟩ := p.cuts _ mk
  refine ⟨_,_,.inr ⟨k,mk,own,rfl,rfl⟩,fun no => by rw [no] at own; contradiction,
    edge,sg _ l,sg _ r,eq,?_⟩
  cases back
  · apply upperVertex_x_injective (p.raw edge.1) adj.1
    exact le_antisymm (le_of_not_gt fun bad => lo.not_ge (adj.2.2.2 _ (p.raw edge.1) bad))
      (le_of_not_gt fun bad => (adj.2.2.1.trans hi).not_ge (edge.2.2.2 _ near bad))
  apply upperVertex_x_injective (p.raw edge.2.1) adj.2.1
  exact le_antisymm (edge.2.2.2 _ near (lo.trans adj.2.2.1)) (adj.2.2.2 _ (p.raw edge.2.1) hi)

end DCH.Unified.Merger.TwoPhaseEngine.Wing
