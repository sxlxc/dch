module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactGuards
public import DCH.Unified.Merger.TwoPhaseEngine.ContactDirection
public import DCH.Unified.Merger.TwoPhaseEngine.ForwardProbe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open DisjointCoreWindow DisjointCoreCreate.Bridge Refine Filter Set
variable {x : Data} {sd : Bool} {T : Finset Point} {H : Finset Shortcut}
  {a b v w : Loc} {k : Cut}

/-- The physical path contains precisely the surviving vertices of the lane.
The guards remain valid when an edit removes a defining tip. -/
def visible (T : Finset Point) (H : Finset Shortcut) := upperVertices T ∩ ClippedChain T H

structure AccessPath (x : Data) (sd : Bool) (f : Heap) (τ : Params)
    (T : Finset Point) (H : Finset Shortcut) (loc : Point → Loc) : Prop where
  inverse : ∀ a ∈ x.lane sd, loc (a.eval τ) = a
  onLane : ∀ p ∈ upperVertices T, loc p ∈ x.lane sd ∧ (loc p).eval τ = p
  clear : ∀ a ∈ x.lane sd, a.eval τ ∈ ClippedChain T H ↔ a.shortcut = none
  step : ∀ a b, Adjacent (visible T H) a b →
    Wing.Hop f true (loc a) (loc b) ∧ Wing.Hop f false (loc b) (loc a)

theorem access_path (lane : LaneAccess x sd f τ T)
    (owners : CutList.CurrentOwners τ x sd) (runs : ClearGuards x sd f τ)
    (region : clippedRegion (upperClosure T) (x.family τ sd) = clippedRegion (upperClosure T) H)
    (fallback : Loc) : ∃ loc, AccessPath x sd f τ T H loc := by
  have clear (a) (m : a ∈ x.lane sd) : a.eval τ ∈ ClippedChain T H ↔ a.shortcut = none := by
    rw [ClippedChain,←region];exact physical_chain lane owners m
  obtain ⟨loc,inv,both⟩ := direct_road lane fallback
  have rd := both true
  refine ⟨loc,inv,fun _ m => ⟨rd.mem _ m,rd.eval _ m⟩,clear,?_⟩
  rintro a b ⟨⟨va,ca⟩,⟨vb,cb⟩,lt,no⟩
  have ma := rd.mem _ va
  have mb := rd.mem _ vb
  apply ClearEdge.both _ lane runs
  refine ⟨ma,mb,(clear _ ma).mp ?_,(clear _ mb).mp ?_,?_,?_⟩
  · rwa [rd.eval _ va]
  · rwa [rd.eval _ vb]
  · rwa [rd.eval _ va,rd.eval _ vb]
  intro v mv gap free
  rw [rd.eval _ va,rd.eval _ vb] at gap
  have old : v.eval τ ∈ upperVertices T := by
    rw [←mem_upperChain,←lane.chain.order];exact List.mem_map_of_mem mv
  exact gap.2.not_ge (no _ ⟨old,(clear _ mv).mpr free⟩ gap.1)

variable {loc : Point → Loc}

theorem AccessPath.complete (path : AccessPath x sd f τ T H loc)
    (pin : PinnedLane x f sd) (all : ClippedChain T H ⊆ upperVertices T) :
    (∀ a ∈ ClippedChain T H, loc a ∈ x.lane sd) ∧ ∀ east, Wing.Path east T H τ f loc := by
  have eq : visible T H = ClippedChain T H := inter_eq_right.mpr all
  have move := path.step
  rw [eq] at move
  refine ⟨fun _ m => (path.onLane _ (all m)).1,fun e =>
    ⟨fun _ m => (path.onLane _ (all m)).2,fun _ m => pin.caches _ (path.onLane _ (all m)).1,?_⟩⟩
  intro a b adj
  cases e
  · exact (move b a adj).2
  exact (move a b adj).1

theorem AccessPath.raw (path : AccessPath x sd f τ T H loc)
    (lane : LaneAccess x sd f τ T) :
    (∀ a ∈ ClippedChain T ∅, loc a ∈ x.lane sd) ∧ ∀ east, Wing.RawPath east T τ f loc := by
  have named (z) (m : z ∈ ClippedChain T ∅) := path.onLane z ((raw_chain T) ▸ m)
  refine ⟨fun _ m => (named _ m).1,fun east => ⟨fun _ m => (named _ m).2,
    fun _ m => lane.pin.caches _ (named _ m).1,?_⟩⟩
  intro a b edge
  rw [Wing.Arc,raw_chain] at edge
  obtain ⟨p,q,pair,lp,rq⟩ := DisjointCoreCreate.Bridge.from_adjacent lane.chain.order edge
  have one := path.inverse p pair.mem.1
  have two := path.inverse q pair.mem.2
  rw [lp] at one
  rw [rq] at two
  cases east
  · change loc b = p at one
    change loc a = q at two
    rw [one,two]
    exact (direct_pair lane pair).2
  change loc a = p at one
  change loc b = q at two
  rw [one,two]
  exact (direct_pair lane pair).1

theorem Input.sight {S : Finset Point} {g : Heap} {j : Job S T H} {start : Point}
    (input : Input x sd f τ S T H loc)
    (cur : field g j.z.addr 7 = .ptr (loc start).addr)
    (sub : CertRefine.Seed.Contains f (g.erase j.z.addr))
    (inner : j.z.inner ⊆ x.lane sd) (mem : start ∈ ClippedChain T ∅)
    (le : start.1 ≤ j.a.point.1) : Sight j τ g f loc start := by
  obtain ⟨_,_,eq⟩ := List.append_of_mem (input.mem _ mem)
  obtain ⟨_,rd,_,ptr,_⟩ := input.other.pin.links _ _ _ eq
  exact ⟨cur,⟨_,rd,ptr⟩,input.paths true,sub,input.cuts,mem,le,fun _ m => input.lane.pin.caches _ (inner m),
    fun _ m _ n => input.signs.ends _ (inner m) _ (input.mem _ n),
    fun _ m _ _ adj => input.signs.first _ (inner m) _ (input.mem _ adj.1) _ (input.mem _ adj.2.1)⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
