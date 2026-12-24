module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Bank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront
open TieBookWrapper (Heap Row Mem Split)
open MergerBands GuardWindow GuardWindowBridge Schedule Queue
open FingerTree24Mut (Step)
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreWindow SpineCore SpineFront PerturbCmp Filter
open TieBookWrapper (Name)
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open Start.Bridge (side hull_of_side union_sides)
open Set

variable {x y : Data} {h g base : Heap} {root : ℕ} {I J A B : Inputs} {K G : Finset Point}
  {u : Name} {w : Words} {a : Anchors} {lo hi v : Loc} {b flip d dir : Bool}
  {pkt : List Point} {vs : List Loc} {p : Point} {o : OwnerRec} {τ : Params} {j : Fin 6}

open DCH.Merger.Physical.BridgeCode BypassTable Overlay CutList
variable {e : Point × Point} {view : SpliceView}


variable {fresh : List Point}

structure Window (x : Data) (root : ℕ) (base : Heap) (I A B : Inputs) (τ : Params)
    (a : Anchors) (lo hi : Loc) (b : Bool) (view : SpliceView) (fresh : List Point) : Prop where
  graph : Graph x root base
  pad : TieBookWrapper.Padded I A
  cert : Certificate τ A x
  near : DisjointCoreFront.Neighbors x b a lo hi
  tst : TestCase x b a lo hi τ A (side B b) view
  step : PosState.TicketStep A b (a.pivot.eval τ) fresh B

namespace Window
variable (W : Window x root base I A B τ a lo hi b view fresh)
local notation "P" => a.pivot.eval τ
local notation "L" => lo.eval τ
local notation "R" => hi.eval τ
local notation "M" => bank x lo a.pivot hi τ
local notation "D" => damageOwners x lo a.pivot hi

include W

theorem active (m : o ∈ DisjointCoreFront.owners x) (dir : Bool) :
    (arm τ o dir).active P L R ↔ Active lo a.pivot hi o dir := by
  obtain ⟨s,t⟩ := on_lane W.graph W.pad W.cert m dir
  have inj {v : Loc} (mem : v ∈ x.all) :
      (o.src dir).eval τ = v.eval τ ↔ (o.src dir).node = v.node := by
    rw [nodeInj W.graph (inAll s) mem]
    exact ⟨List.inj_on_of_nodup_map (eval_simple W.pad W.cert) (inAll s) mem,congrArg _⟩
  have lg := W.tst.lane
  have r : redirect lo a.pivot hi o dir ∈ x.all := by
    unfold redirect
    split
    · split <;> exact inAll (lg (by simp))
    exact inAll t
  unfold Leg.active Active
  rw [arm_target W.graph W.pad W.cert W.near m dir]
  change ((o.src dir).eval τ ≠ P ∧ (o.src dir).eval τ ≠ _) ↔ _
  simp only [ne_eq,inj (inAll (lg (by simp : a.pivot ∈ [lo,a.pivot,hi]))),inj r]

theorem pairs :
    e ∈ savedPairs (M d) ↔ ∃ o ∈ D, ∃ dir,
      (o.dst dir).side = d ∧ (arm τ o dir).active P L R ∧ e = (arm τ o dir).pair P L R := by
  rw [bank_mem W.cert]
  refine exists_congr (fun o => and_congr_right (fun m => exists_congr (fun dir => ?_)))
  simp only [W.active (owners_mem m),Leg.pair,arm_target W.graph W.pad W.cert W.near (owners_mem m)]
  rfl

theorem live (d : Bool) : P ∈ upperVertices (side A d ∪ side A (!d) : Finset Point) := by
  rw [union_sides _ rfl]
  exact mem_upperChain.mp W.step.edit.exposed

theorem dst (m : o ∈ DisjointCoreFront.owners x) (eq : (arm τ o dir).dst = P) :
    (o.dst dir).side = b := by
  rw [arm_dst] at eq
  have mp := W.tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  have md := (on_lane W.graph W.pad W.cert m dir).2
  have same := List.inj_on_of_nodup_map (eval_simple W.pad W.cert) (inAll md) (inAll mp) eq
  rw [same,lane_side W.graph mp]

theorem ends (m : o ∈ DisjointCoreFront.owners x) (eq : (arm τ o dir).dst = P) :
    Leg.Limits (side A (o.dst dir).side) P L R ∧ L ∈ side A (o.dst dir).side ∧ R ∈ side A (o.dst dir).side := by
  have lim : Leg.Limits (side A b) view.old L R := @Leg.limits _ _ _ _ _ W.tst.valid W.tst.left W.tst.right
  rw [W.tst.old] at lim
  rw [W.dst m eq]
  exact ⟨lim, upperVertices_subset _ (W.tst.valid.old_left_link W.tst.left).1,
    upperVertices_subset _ (W.tst.valid.old_right_link W.tst.right).2.1⟩

theorem model (key : e ∈ savedPairs (M d)) : PairModel A B b d e := by
  obtain ⟨o,h,dir,sd,act,rfl⟩ := W.pairs.mp key
  subst d
  have m := owners_mem h
  have good := arm_good W.graph W.pad.legal W.cert m dir
  have fixed : side B (!b) = side A (!b) := by rw [←W.step.result]; unfold side; rw [fixedSide]
  unfold PairModel
  split
  next eq =>
    rw [eq] at good ⊢
    change EditedArc (side B b) (side B (!b)) (arm τ o dir).source ((arm τ o dir).target P L R)
    rw [fixed,←W.tst.old]
    have shrink := W.step.edit.shrinking
    rw [W.step.result] at shrink
    have dis : Disjoint (side B b) (side B (!b)) := by
      have dis := W.step.apart'
      cases b
      · exact dis
      exact dis.symm
    rw [fixed] at dis
    exact good.edited W.tst.valid shrink dis (W.tst.old.symm ▸ W.live b)
      W.tst.left W.tst.right (W.tst.old.symm ▸ act.1)
  next ne =>
    have keep : side B (o.dst dir).side = side A (o.dst dir).side := by
      rw [show (o.dst dir).side = !b by exact Bool.eq_not_of_ne ne];exact fixed
    have off : (arm τ o dir).dst ≠ P := fun hit => ne (W.dst m hit)
    change Nonempty (SurvivingArc (side B (o.dst dir).side) _ (arm τ o dir).source ((arm τ o dir).target P L R))
    rw [keep,Leg.target,ite_eq_right off]
    exact good.survives

theorem separated (d : Bool) : GeometricallySeparated (savedPairs (M d)) := by
  have span {o : OwnerRec} {dir : Bool} (mem : o ∈ D) (act : (arm τ o dir).active P L R) :=
    ((arm_good W.graph W.pad.legal W.cert (owners_mem mem) dir).span act.1
      (fun eq => (W.ends (owners_mem mem) eq).1)).1
  intro f hf g hg ne
  obtain ⟨o,m,dir,s,act,rfl⟩ := W.pairs.mp hf
  obtain ⟨z,n,d',t,act',rfl⟩ := W.pairs.mp hg
  have distinct : o.edge τ ≠ z.edge τ := by
    intro eq
    have nd := (W.cert.bridges.map Prod.fst).nodup_iff.mpr (bridge_contacts W.pad.legal false)
    rw [List.map_map] at nd
    obtain rfl := List.inj_on_of_nodup_map nd (owners_mem m) (owners_mem n) (congrArg Prod.fst eq)
    have h := ((selected W.cert (owners_mem m)).mp s).trans ((selected W.cert (owners_mem m)).mp t).symm
    exact ne (h ▸ rfl)
  rcases edges_ordered upperVertex_x_injective (owner_span W.graph W.cert.bare W.pad.legal (owners_mem m)).1
      (owner_span W.graph W.cert.bare W.pad.legal (owners_mem n)).1 distinct with before | after_
  · exact .inl ((span m act).2.trans (before.trans (span n act').1))
  exact .inr ((span n act').2.trans (after_.trans (span m act).1))

end Window

end DCH.Unified.Merger.PhysMergerFinal.Cost
