module
public import DCH.Unified.Merger.TwoPhaseEngine.RayProfile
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

def Accurate (x : Data) (sd : Bool) (τ : Params) (d : Line) :=
  ∀ w : Loc, w.point ∈ (x.lane sd).map Loc.point → CorrectSign τ d w

structure Projection (back : Bool) (τ : Params) (T : Finset Point) (G : Finset Shortcut)
    (d : Line) (u w : Loc) : Prop where
  sign : CorrectSign τ d w
  visible : w.eval τ ∈ ClippedChain T G
  dir : ahead back (u.eval τ) (w.eval τ)
  least : ∀ z ∈ ClippedChain T G, ahead back (u.eval τ) z → ahead back (w.eval τ) z

variable {d : Line}

theorem Profile.projection (p : Profile x sd τ T G) (pin : PinnedLane x f sd)
    (sg : Accurate x sd τ d) (m : u ∈ x.lane sd) :
    Projection back τ T G d u (sample x sd back u) := by
  rcases p.project (back:=back) pin m with ⟨plain,e⟩ | ⟨k,mk,_,e,lo,hi⟩
  · rw [e]
    exact ⟨sg _ (List.mem_map_of_mem m),(p.clear _ m).mpr plain,by cases back <;> exact le_rfl,
      fun _ _ h => h⟩
  obtain ⟨edge,l,r,_⟩ := p.cuts _ mk
  rw [e]
  cases back
  · exact ⟨sg _ r,edge.2.1,hi.le,fun z mz le => edge.2.2.2 _ mz (lo.trans_le le)⟩
  exact ⟨sg _ l,edge.1,lo.le,fun z mz le =>
    le_of_not_gt fun bad => hi.not_ge ((edge.2.2.2 z mz bad).trans le)⟩

theorem Stops.inner_clear (stop : Stops x sd back d v u) (p : Profile x sd τ T G)
    (pin : PinnedLane x f sd) (sg : Accurate x sd τ d)
    (pos : side d (sample x sd back v) = true) : v.shortcut = none := by
  have l := p.projection (back:=back) pin sg stop.1.mem.1
  have r := p.projection (back:=back) pin sg stop.1.mem.2
  have adj := stop.1.adjacent p
  have vf := p.raw l.visible
  by_contra ne
  have diff : (sample x sd back v).eval τ ≠ v.eval τ :=
    fun e => ne ((p.clear _ stop.1.mem.1).mp (e ▸ l.visible))
  have same : (sample x sd back v).eval τ = (sample x sd back u).eval τ := by
    apply upperVertex_x_injective vf (p.raw r.visible)
    cases back
    · have lt := lt_of_le_of_ne l.dir (fun eq => diff (upperVertex_x_injective vf adj.1 eq.symm))
      exact le_antisymm (l.least _ r.visible (adj.2.2.1.le.trans r.dir))
        (r.least _ l.visible (adj.2.2.2 _ vf lt))
    have lt := lt_of_le_of_ne l.dir (fun eq => diff (upperVertex_x_injective vf adj.2.1 eq))
    have le := le_of_not_gt fun bad => lt.not_ge (adj.2.2.2 _ vf bad)
    exact le_antisymm (r.least _ l.visible le) (l.least _ r.visible (r.dir.trans adj.2.2.1.le))
  have above := (side_iff l.sign).mp pos
  rw [same] at above
  exact Bool.noConfusion (stop.2.symm.trans ((side_iff r.sign).mpr above))

end DCH.Unified.Merger.TwoPhaseEngine.Wing
