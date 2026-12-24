module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Effect
public import DCH.Unified.Merger.PhysMergerFinal.HistoricalReady
public import DCH.Unified.Merger.SpineFront.Forecast
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Polarity
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Confined
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Leg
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

def Active (lo p hi : Loc) (o : OwnerRec) (dir : Bool) :=
  (o.src dir).node ≠ p.node ∧ (o.src dir).node ≠ (redirect lo p hi o dir).node

theorem Encodes.signals (code : Encodes w j o) (nodes : Nodes w lo v hi) (dir : Bool) :
    w (src (j,dir)) = .ptr (o.src dir).node ∧
    w (aim w (j,dir)) = .ptr (redirect lo v hi o dir).node ∧
    (enabled w (j,dir) ↔ Active lo v hi o dir) := by
  obtain ⟨m,n,s,t⟩ := code
  obtain ⟨left,mid,right,nil⟩ := nodes
  cases dir
  · by_cases e : o.left.node = v.node <;>
      simp [enabled,Active,redirect,aim,src,dst,OwnerRec.src,OwnerRec.dst,m,s,t,left,right,nil,e]
  by_cases e : o.right.node = v.node <;>
    simp [enabled,Active,redirect,aim,src,dst,OwnerRec.src,OwnerRec.dst,n,t,left,mid,nil,e]

theorem Recorded.active (rec_ : Recorded w x lo v hi) {c : Key} (yes : enabled w c) :
    ∃ o ∈ damageOwners x lo v hi, w (src c) = .ptr (o.src c.2).node ∧
      w (aim w c) = .ptr (redirect lo v hi o c.2).node ∧ Active lo v hi o c.2 := by
  rcases rec_.valid c.1 with off|⟨r,m,code⟩
  · exact (yes.1 (off.trans rec_.nodes.zero.symm)).elim
  obtain ⟨s,t,e⟩ := code.signals rec_.nodes c.2
  exact ⟨_,m,s,t,e.mp yes⟩

theorem Recorded.writes (rec_ : Recorded w x lo v hi) {i : ℕ} {k : Fin 10} {z : Word} :
    Writes w cells i k z ↔
      ∃ o ∈ damageOwners x lo v hi, ∃ dir, Active lo v hi o dir ∧
      (o.src dir).node = i ∧ k = bypassField dir ∧ z = .ptr (redirect lo v hi o dir).node := by
  constructor
  · rintro ⟨c,_,yes,raw,f,eq⟩
    obtain ⟨r,m,s,t,e⟩ := rec_.active yes
    exact ⟨r,m,_,e,Word.ptr.inj (s.symm.trans raw),f,eq.trans t⟩
  rintro ⟨r,m,d,a,rfl,rfl,rfl⟩
  obtain ⟨j,code⟩ := rec_.covers _ m
  obtain ⟨s,t,e⟩ := code.signals rec_.nodes d
  exact ⟨(j,d),by cases d <;> simp [cells],e.mpr a,s,rfl,t.symm⟩

theorem on_lane (graph : Graph x root base) (pad : TieBookWrapper.Padded I A)
    (cert : Certificate τ A x) (owner : o ∈ DisjointCoreFront.owners x) (d : Bool) :
    o.src d ∈ x.lane (o.dst d).side ∧ o.dst d ∈ x.lane (o.dst d).side := by
  obtain ⟨l,r,s,t⟩ := Placement.ownerEnds graph o owner
  have old : o.src d ∈ x.all := by cases d <;> assumption
  have dst : o.dst d ∈ x.all := by cases d <;> assumption
  have mem := (armData graph pad.legal cert owner d).2.1
  have hit := mem_upperChain.mpr mem
  rw [← pad.legal.side_canonical,← (cert.directions _).source] at hit
  obtain ⟨z,m,eq⟩ := List.mem_map.mp hit
  obtain rfl := List.inj_on_of_nodup_map (eval_simple pad cert) (inAll m) old eq
  obtain ⟨_,_,lk,_⟩ := locate_node graph dst
  exact ⟨m,List.mem_of_getElem? lk⟩

theorem kept (model : Forecast x y I J K G b flip a lo hi pkt vs)
    (m : v ∈ x.lane d) (off : v ≠ a.pivot) : v ∈ y.lane d := by
  by_cases e : d = b
  · subst d
    obtain ⟨pre,tail,old,now⟩ := model.span
    simp [old,off] at m
    simp [now];tauto
  have eq : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [eq,model.other,←eq]
  exact m

theorem endpoints (graph : Graph x root base) (pad : TieBookWrapper.Padded I A)
    (cert : Certificate τ A x) (model : Forecast x y I J K G b flip a lo hi pkt vs)
    (owner : o ∈ DisjointCoreFront.owners x) (active : Active lo a.pivot hi o dir) :
    o.src dir ∈ y.lane (o.dst dir).side ∧ redirect lo a.pivot hi o dir ∈ y.lane (o.dst dir).side := by
  obtain ⟨s,t⟩ := on_lane graph pad cert owner dir
  refine ⟨kept model s (fun e => active.1 (congrArg _ e)),?_⟩
  unfold redirect
  split
  next hit =>
    obtain ⟨_,_,old,now⟩ := model.span
    have pv : a.pivot ∈ x.lane b := by simp [old]
    have e := (nodeInj graph (inAll t) (inAll pv)).mp hit
    rw [e,lane_side graph pv,now]
    split <;> simp
  next off => exact kept model t (fun e => off (congrArg _ e))

theorem direction (graph : Graph x root base) (pad : TieBookWrapper.Padded I A)
    (cert : Certificate τ A x) (near : DisjointCoreFront.Neighbors x b a lo hi)
    (owner : o ∈ DisjointCoreFront.owners x) (active : Active lo a.pivot hi o dir) :
    if dir then ((o.src dir).eval τ).1 < ((redirect lo a.pivot hi o dir).eval τ).1
      else ((redirect lo a.pivot hi o dir).eval τ).1 < ((o.src dir).eval τ).1 := by
  have diff : (o.src dir).node ≠ (o.dst dir).node := by
    intro e
    by_cases eq : (o.dst dir).node = a.pivot.node
    · exact active.1 (e.trans eq)
    exact active.2 (by rw [redirect,ite_eq_right eq];exact e)
  have go := retarget_ordered graph pad cert near owner dir active.2
  rw [show forward o dir = dir from ite_eq_right diff] at go
  exact go

end DCH.Unified.Merger.PhysMergerFinal.Cost
