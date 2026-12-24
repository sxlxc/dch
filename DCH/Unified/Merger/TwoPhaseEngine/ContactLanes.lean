module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactSearch
public import DCH.Unified.Merger.TwoPhaseEngine.RawGeometry
public import DCH.Unified.Merger.TwoPhaseEngine.FrontJobs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open DisjointCoreCreate.Bridge Refine Filter
variable {data : Data} {sd : Bool} {S T : Finset Point} {H : Finset Shortcut}

theorem direct_pair (lane : LaneAccess data sd f τ S) {a b : Loc}
    (adj : Consecutive (data.lane sd) a b) :
    DirectLink f true a b ∧ DirectLink f false b a := by
  obtain ⟨_,ca,_,_,_,pa⟩ := lane.cache _ adj.mem.1
  obtain ⟨_,cb,_,_,_,pb⟩ := lane.cache _ adj.mem.2
  obtain ⟨pre,post,eq⟩ := adj
  obtain ⟨_,ra,next,ka,_⟩ := lane.pin.links _ _ _ eq
  obtain ⟨_,rb,_,kb,prev,_⟩ := lane.pin.links (pre++[a]) b post (by simp [eq])
  have back : Direct.last (pre++[a]) = .ptr a.addr := by simp [Direct.last,DCH.Unified.JoinDelete.optPtr]
  exact ⟨⟨_,_,_,ca,pa,ra,next,rb,kb⟩,⟨_,_,_,cb,pb,rb,prev.trans back,ra,ka⟩⟩

theorem direct_road (lane : LaneAccess data sd f τ S) (fallback : Loc) :
    ∃ loc : Point → Loc, (∀ a ∈ data.lane sd, loc (a.eval τ) = a) ∧
      ∀ e, Road true f e τ (data.lane sd) S loc := by
  have nd : ((data.lane sd).map (Loc.eval τ)).Nodup := by
    rw [lane.chain.order]
    exact (upperChain_increasing _).imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  let loc (z : Point) := if m : ∃ a ∈ data.lane sd, a.eval τ = z then m.choose else fallback
  have inv (a) (m : a ∈ data.lane sd) : loc (a.eval τ) = a := by
    have yes : ∃ v ∈ data.lane sd, v.eval τ = a.eval τ := ⟨_,m,rfl⟩
    rw [show loc (a.eval τ) = yes.choose from dite_eq_left yes]
    exact List.inj_on_of_nodup_map nd yes.choose_spec.1 m yes.choose_spec.2
  have info (z) (mem : z ∈ upperVertices S) : loc z ∈ data.lane sd ∧ (loc z).eval τ = z := by
    have m := mem_upperChain.mpr mem
    rw [←lane.chain.order] at m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    rw [inv _ ma];exact ⟨ma,rfl⟩
  refine ⟨loc,inv,fun e => ⟨fun _ m => (info _ m).2,fun _ m => (info _ m).1,?_⟩⟩
  intro a b edge
  cases e
  · change Adjacent _ b a at edge
    obtain ⟨p,q,adj,rfl,rfl⟩ := from_adjacent lane.chain.order edge
    rw [inv _ adj.mem.1,inv _ adj.mem.2]
    exact (direct_pair lane adj).2
  change Adjacent _ a b at edge
  obtain ⟨p,q,adj,rfl,rfl⟩ := from_adjacent lane.chain.order edge
  rw [inv _ adj.mem.1,inv _ adj.mem.2]
  exact (direct_pair lane adj).1

theorem raw_road {loc : Point → Loc} {ys : List Loc} (path : Wing.RawPath east T τ f loc)
    (mem : ∀ a ∈ ClippedChain T ∅, loc a ∈ ys) :
    Road false f east τ ys T loc := by
  have eq : upperVertices T = ClippedChain T ∅ := (raw_chain _).symm
  refine ⟨fun _ m => path.eval _ (eq ▸ m),fun _ m => mem _ (eq ▸ m),?_⟩
  intro a b edge
  rw [Arc,eq] at edge
  exact path.edge _ _ edge

end DCH.Unified.Merger.TwoPhaseEngine.Contact
