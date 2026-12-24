module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Touch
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

open DCH.Merger.Physical.BridgeCode CutList

def arm (τ : Params) (o : OwnerRec) (dir : Bool) : Leg :=
  ⟨dir,o.edge τ,(o.src dir).eval τ⟩

theorem arm_dst : (arm τ o dir).dst = (o.dst dir).eval τ := by cases dir <;> rfl

theorem arm_good (graph : Graph x root base) (legal : A.Legal) (cert : Certificate τ A x)
    (owner : o ∈ DisjointCoreFront.owners x) (dir : Bool) :
    (arm τ o dir).Good (side A (o.dst dir).side) (side A (!(o.dst dir).side)) := by
  obtain ⟨l,r,_⟩ := Placement.ownerEnds graph o owner
  have mem (v : Loc) (m : v ∈ x.all) : v.eval τ ∈ side A v.side := by
    obtain ⟨_,_,hit,_⟩ := locate_node graph m
    rw [side,List.mem_toFinset,← (cert.directions _).source]
    exact List.mem_map_of_mem (List.mem_of_getElem? hit)
  have adj := (owner_span graph cert.bare legal owner).1
  obtain ⟨z,m,k⟩ := List.mem_filterMap.mp owner
  obtain ⟨opp,can⟩ := cert.sources z m o k
  rw [← union_sides A opp] at adj
  cases dir
  · change (arm τ o false).Good (side A o.left.side) (side A (!o.left.side))
    rw [←opp]
    exact ⟨mem _ l,mem _ r,adj,_,can⟩
  change (arm τ o true).Good (side A o.right.side) (side A (!o.right.side))
  rw [show (!o.right.side) = o.left.side by simp [opp]]
  exact ⟨mem _ l,mem _ r,adj,_,can⟩

theorem arm_target (graph : Graph x root base) (pad : TieBookWrapper.Padded I A)
    (cert : Certificate τ A x) (near : DisjointCoreFront.Neighbors x b a lo hi)
    (owner : o ∈ DisjointCoreFront.owners x) (dir : Bool) :
    (arm τ o dir).target (a.pivot.eval τ) (lo.eval τ) (hi.eval τ) =
      (redirect lo a.pivot hi o dir).eval τ := by
  have dst := inAll (on_lane graph pad cert owner dir).2
  have pv := inAll (anchor_lane near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  have e : (o.dst dir).eval τ = a.pivot.eval τ ↔ (o.dst dir).node = a.pivot.node := by
    rw [nodeInj graph dst pv]
    exact ⟨List.inj_on_of_nodup_map (eval_simple pad cert) dst pv,congrArg _⟩
  simp only [Leg.target,arm_dst,e,redirect]
  split
  · cases dir <;> rfl
  rfl

theorem Leg.Good.retained {S T U : Finset Point} {c : Leg} {e : Point}
    (ok : c.Good S T) (src : c.source ∈ U) (dst : c.dst ∈ U)
    (shrink : upperClosure U ⊆ upperClosure S)
    (left : e ∈ upperHull U) (right : e ∈ upperHull T) :
    e.1 ∉ Ioo (min c.source.1 c.dst.1) (max c.source.1 c.dst.1) := by
  unfold Good at ok
  unfold Leg.dst at dst ⊢
  split at ok
  next eq =>
    rw [ite_eq_left eq] at dst ⊢
    obtain ⟨l,r,adj,a,ev⟩ := ok
    exact (Start.Bridge.protect ev adj l r l dst Subset.rfl shrink right left).2 src
  next eq =>
    rw [ite_eq_right eq] at dst ⊢
    obtain ⟨l,r,adj,a,ev⟩ := ok
    exact (Start.Bridge.protect ev adj l r dst r shrink Subset.rfl left right).1 src

theorem tests (lay : HistoricalLayout x root I K u base)
    (edit : PerturbedEdit I K b p pkt J G flip)
    (near : DisjointCoreFront.Neighbors x b a lo hi) (addr : a.pivot.addr = u p) :
    ∀ᶠ τ in levels, ∃ view,
      TestCase x b a lo hi τ (painted τ I K) ((painted τ J G).side b).toFinset view := by
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  have pt : a.pivot.point = real K b p := by
    obtain ⟨left,right,eq⟩ := near.span
    have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [eq])
    obtain ⟨v,m,pt,ptr⟩ := lay.logical.names p edit.pivot.1
    have nd := live.graph.unique
    simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
    have same := List.inj_on_of_nodup_map nd.2.1.1.1.1 mp (inAll m) (addr.trans ptr.symm)
    rw [same,pt,edit.pivot.2.1]
  filter_upwards [lay.logical.cert,edit.geometry] with τ cert call
  obtain ⟨step,gone,_⟩ := call
  have point : a.pivot.eval τ = TieBookWrapper.winner τ I K p := by
    rw [Loc.eval,pt,TieBookWrapper.winner,Function.comp_apply,Tie.key,edit.pivot.2.1]
    cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
  rw [←point] at step gone
  obtain ⟨view,tst,_⟩ := makeView (cert.directions b) near.span step gone
  exact ⟨view,tst⟩

end DCH.Unified.Merger.PhysMergerFinal.Cost
