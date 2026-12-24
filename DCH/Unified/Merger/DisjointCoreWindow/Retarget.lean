module
public import DCH.Unified.Merger.DisjointCoreWindow.RetireBatch
public import DCH.Unified.Merger.GuardWindow.Directory
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open PerturbCmp DCH.Merger.Physical

def redirect (lo v hi : Loc) (o : OwnerRec) (d : Bool) : Loc :=
  if (o.dst d).node = v.node then (if d then lo else hi) else o.dst d

def forward (o : OwnerRec) (d : Bool) :=
  if (o.src d).node = (o.dst d).node then !d else d

def asCell (t : Params) (v : Loc) : Cell := ⟨v.node,v.node,v.eval t⟩

def command (t : Params) (lo v hi : Loc) (o : OwnerRec) (d : Bool) :=
  (asCell t (o.src d), asCell t (redirect lo v hi o d))

def Ordered (t : Params) (lo v hi : Loc) (o : OwnerRec) (d : Bool) :=
  let z := command t lo v hi o d
  z.1.addr ≠ z.2.addr →
    if forward o d then z.1.point.1 < z.2.point.1 else z.2.point.1 < z.1.point.1

variable {x : Data} {r : ℕ} {h : Heap} {o : OwnerRec} {t : Params}
  {I J : Inputs} {b : Bool} {a : Anchors} {lo hi : Loc}

theorem nodeInj (graph : Graph x r h) {v w : Loc} (mv : v ∈ x.all) (mw : w ∈ x.all) :
    v.node = w.node ↔ v = w := by
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  exact ⟨List.inj_on_of_nodup_map nd.2.1.1.2.1 mv mw,congrArg _⟩

theorem armData (graph : Graph x r h) (legal : J.Legal) (c : Certificate t J x)
    (m : o ∈ owners x) (d : Bool) :
    let U := upperVertices (J.side (o.dst d).side).toFinset
    (o.dst d).eval t ∈ U ∧ (o.src d).eval t ∈ U ∧
    (if d then ((o.src d).eval t).1 ≤ ((o.dst d).eval t).1
     else ((o.dst d).eval t).1 ≤ ((o.src d).eval t).1) := by
  have mem (v : Loc) (mv : v ∈ x.all) : v.eval t ∈ (J.side v.side).toFinset := by
    obtain ⟨_,_,hit,_⟩ := locate_node graph mv
    rw [List.mem_toFinset,← (c.directions _).source]
    exact List.mem_map_of_mem (List.mem_of_getElem? hit)
  obtain ⟨l,r,_⟩ := Placement.ownerEnds graph o m
  obtain ⟨adj,_⟩ := owner_span graph c.bare legal m
  obtain ⟨z,k,e⟩ := List.mem_filterMap.mp m
  obtain ⟨opp,can⟩ := c.sources z k o e
  have both : (J.side o.left.side).toFinset ∪ (J.side o.right.side).toFinset = J.points := by
    rw [opp];cases o.left.side <;> simp [Inputs.side,Inputs.points,Finset.union_comm]
  obtain ⟨u,v,la,_,br,_⟩ := can.sources (by rw [both];exact adj) (mem _ l) (mem _ r)
  have vert (w : Loc) (mw : w ∈ x.all) : w.eval t ∈ upperVertices (J.side w.side).toFinset :=
    mem_upperChain.mp (by rw [← legal.side_canonical];exact List.mem_toFinset.mp (mem w mw))
  cases d
  · exact ⟨vert _ l,u,la⟩
  exact ⟨vert _ r,v,br⟩

theorem retarget_ordered (graph : Graph x r h) (pad : TieBookWrapper.Padded I J)
    (c : Certificate t J x) (n : DisjointCoreFront.Neighbors x b a lo hi)
    (m : o ∈ owners x) (d : Bool) : Ordered t lo a.pivot hi o d := by
  obtain ⟨l,r,ls,rs⟩ := Placement.ownerEnds graph o m
  have src : o.src d ∈ x.all := by cases d <;> assumption
  have dst : o.dst d ∈ x.all := by cases d <;> assumption
  obtain ⟨_,_,span⟩ := n.span
  have pv : a.pivot ∈ x.lane b := by simp [span]
  have inj := eval_simple pad c
  have strict {u v : Loc} {S : Finset Point} (mu : u ∈ x.all) (mv : v ∈ x.all)
      (hu : u.eval t ∈ upperVertices S) (hv : v.eval t ∈ upperVertices S)
      (ne : u.node ≠ v.node) (le : (u.eval t).1 ≤ (v.eval t).1) :
      (u.eval t).1 < (v.eval t).1 := le.lt_of_ne fun eq => ne (congrArg Loc.node
    (List.inj_on_of_nodup_map inj mu mv (upperVertex_x_injective hu hv eq)))
  obtain ⟨mc,ms,le⟩ := armData graph pad.legal c m d
  simp only [Ordered,command,asCell,redirect]
  by_cases hit : (o.dst d).node = a.pivot.node
  swap
  · rw [ite_eq_right hit]
    intro ne
    rw [show forward o d = d from ite_eq_right ne]
    cases d
    · exact strict dst src mc ms ne.symm le
    exact strict src dst ms mc ne le
  have eq := (nodeInj graph dst (inAll pv)).mp hit
  have side := lane_side graph pv
  obtain ⟨west,east⟩ := edited_edges pad.legal c n
  rw [ite_eq_left hit]
  rw [eq,side] at mc ms
  by_cases same : (o.src d).node = (o.dst d).node
  · rw [show forward o d = !d from ite_eq_left same,(nodeInj graph src dst).mp same,eq]
    intro _
    cases d
    · exact east.2.2.1
    exact west.2.2.1
  rw [show forward o d = d from ite_eq_right same]
  rw [eq] at le same
  intro ne
  cases d
  · have lt := strict (inAll pv) src mc ms (Ne.symm same) le
    exact strict (inAll (b:=b) (by simp [span])) src east.2.1 ms ne.symm (east.2.2.2 _ ms lt)
  have lt := strict src (inAll pv) ms mc same le
  exact strict src (inAll (b:=b) (by simp [span])) ms west.1 ne
    (le_of_not_gt fun bad => lt.not_ge (west.2.2.2 _ ms bad))

end DCH.Unified.Merger.DisjointCoreWindow
