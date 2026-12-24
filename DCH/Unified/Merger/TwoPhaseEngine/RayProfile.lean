module
public import DCH.Unified.Merger.TwoPhaseEngine.RayExterior
public import DCH.Unified.Merger.TwoPhaseEngine.ContactPaths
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

open DisjointCoreCreate.Bridge

structure Profile (x : Data) (sd : Bool) (τ : Params) (T : Finset Point)
    (G : Finset Shortcut) : Prop where
  chain : (x.lane sd).map (Loc.eval τ) = UpperChain T
  raw : ClippedChain T G ⊆ upperVertices T
  clear : ∀ w ∈ x.lane sd, w.eval τ ∈ ClippedChain T G ↔ w.shortcut = none
  cuts : ∀ k ∈ x.cuts sd,
    Adjacent (ClippedChain T G) (k.left.eval τ) (k.right.eval τ) ∧
    k.left.point ∈ (x.lane sd).map Loc.point ∧ k.right.point ∈ (x.lane sd).map Loc.point ∧
    ∀ w ∈ x.lane sd, w.shortcut = some k.addr ↔
      (w.eval τ).1 ∈ Set.Ioo (k.left.eval τ).1 (k.right.eval τ).1

theorem profile_of_guards {loc : Point → Loc} (lane : Refine.LaneAccess x sd f τ T)
    (path : Contact.AccessPath x sd f τ T G loc) (guards : Contact.ClearGuards x sd f τ)
    (raw : ClippedChain T G ⊆ upperVertices T)
    (tips : ∀ k ∈ x.cuts sd, k.left.point ∈ (x.lane sd).map Loc.point ∧
      k.right.point ∈ (x.lane sd).map Loc.point) : Profile x sd τ T G := by
  refine ⟨lane.chain.order,raw,path.clear,?_⟩
  intro k mk
  obtain ⟨a,b,br,range,_⟩ := guards k mk
  obtain ⟨l,r⟩ := tips _ mk
  have ea : a.eval τ = k.left.eval τ := congrArg (TaggedPoint.eval τ) (br.leftTip l)
  have eb : b.eval τ = k.right.eval τ := congrArg (TaggedPoint.eval τ) (br.rightTip r)
  rw [ea,eb] at range
  obtain ⟨w,mw,own⟩ := br.nonempty
  obtain ⟨lt,gt⟩ := (range _ mw).mp own
  refine ⟨⟨ea ▸ (path.clear _ br.left).mpr br.clearLeft,
    eb ▸ (path.clear _ br.right).mpr br.clearRight,lt.trans gt,?_⟩,l,r,range⟩
  intro z mz lz
  obtain ⟨mv,ev⟩ := path.onLane _ (raw mz)
  have none := (path.clear _ mv).mp (ev.symm ▸ mz)
  exact le_of_not_gt fun h => by
    have cut := (range _ mv).mpr (by rw [ev];exact ⟨lz,h⟩)
    rw [none] at cut;contradiction

theorem Directed.adjacent (step : Directed x sd back v u) (p : Profile x sd τ T G) :
    if back then Adjacent (upperVertices T) (u.eval τ) (v.eval τ)
    else Adjacent (upperVertices T) (v.eval τ) (u.eval τ) := by
  have pair := step.pair
  cases back
  · exact Consecutive.eval pair.2 p.chain
  exact Consecutive.eval pair.2 p.chain

theorem plain_sample (plain : u.shortcut = none) : sample x sd back u = u := by
  simp [sample,plain]

theorem Profile.project (p : Profile x sd τ T G) (pin : PinnedLane x f sd) (m : u ∈ x.lane sd) :
    (u.shortcut = none ∧ sample x sd back u = u) ∨
      ∃ k ∈ x.cuts sd, u.shortcut = some k.addr ∧ sample x sd back u = outerTip back k ∧
        (u.eval τ).1 ∈ Set.Ioo (k.left.eval τ).1 (k.right.eval τ).1 := by
  unfold sample
  split
  next h =>
    obtain ⟨mk,e⟩ := h.choose_spec
    exact .inr ⟨_,mk,e,rfl,((p.cuts _ mk).2.2.2 _ m).mp e⟩
  next h =>
    cases e : u.shortcut with
    | none => exact .inl ⟨rfl,rfl⟩
    | some i =>
      obtain ⟨k,mk,rfl⟩ := pin.owner _ m i e
      exact (h ⟨_,mk,e⟩).elim

end DCH.Unified.Merger.TwoPhaseEngine.Wing
