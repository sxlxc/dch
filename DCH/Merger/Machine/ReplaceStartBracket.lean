module

public import DCH.Merger.Machine.ReplaceStartMatch
public import DCH.Merger.Machine.SourceFaceIndex
public import DCH.Merger.Machine.BridgeRequestQueue

/-! The three advancing cursors meet the unique source and public
edges containing the event. In particular none of the successful
branches of the merge can be skipped on legal input. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup

namespace Matching
variable {I : Inputs} {xs : List Cell} {z : Tagged} {zs : List Tagged}

open Set
variable {t : Leads} {x : ℝ} {S : Finset Point} {l r : Point}

theorem bracket_edge (chain : xs.map Cell.point=UpperChain S)
    (adj : Adjacent (upperVertices S) l r) (span : x∈Ioo l.1 r.1) :
    ∃ a b,nearPair true x (RayScan.frontier true x xs)=some (a,b) ∧
      a∈xs ∧ b∈xs ∧ a.point=l ∧ b.point=r := by
  have inc : xs.Pairwise (fun a b => a.point.1<b.point.1) :=
    (List.pairwise_map (R:=fun a b : Point => a.1<b.1)).mp (chain ▸ upperChain_increasing S)
  have apart : ∀ c∈xs,c.point.1≠x := by
    intro c m e
    have in_ := mem_upperChain.mp (chain ▸ List.mem_map_of_mem (f:=Cell.point) m :
      c.point∈UpperChain S)
    subst x
    exact span.2.not_ge (adj.2.2.2 c.point in_ span.1)
  obtain ⟨a,ma,ea⟩ := List.mem_map.mp (chain ▸ mem_upperChain.mpr adj.1)
  obtain ⟨b,mb,eb⟩ := List.mem_map.mp (chain ▸ mem_upperChain.mpr adj.2.1)
  obtain ⟨u,w,hit⟩ := bracket_exists xs x inc apart ⟨a,ma,ea ▸ span.1⟩ ⟨b,mb,eb ▸ span.2⟩
  obtain ⟨arc,inside⟩ := bracket_sound _ _ hit
  have other := ClipAccess.source_adjacent chain arc (inside.1.trans inside.2)
  obtain ⟨el,er⟩ := Prod.mk.inj (event_edge_unique upperVertex_x_injective other adj
    .finite (x:=x) inside span)
  exact ⟨u,w,(cached_edge true x xs inc).trans hit,arc.members.1,arc.members.2,el,er⟩

structure Leads.Canonical (I : Inputs) (t : Leads) : Prop where
  left : t.left.map Cell.point=UpperChain I.left.toFinset
  right : t.right.map Cell.point=UpperChain I.right.toFinset
  visible : t.visible.map Cell.point=I.visible

def Match.edge (m : Match) := (m.bridge.1.point,m.bridge.2.point)

structure Across (S : Finset Point) (q : Point) (cs : List Cell) (v : Cell × Cell) : Prop where
  first : v.1∈cs
  last : v.2∈cs
  adj : Adjacent (upperVertices S) v.1.point v.2.point
  span : q.1∈Ioo v.1.point.1 v.2.point.1
  height : q.2=edgeHeight v.1.point v.2.point q.1

structure Match.Valid (I : Inputs) (t : Leads) (m : Match) : Prop where
  issued : m.tag∈I.eventSet
  finite : m.tag.tag=.finite
  left : Across I.left.toFinset m.tag.point t.left m.left
  right : Across I.right.toFinset m.tag.point t.right m.right
  start : m.bridge.1∈t.visible
  stop : m.bridge.2∈t.visible
  assigned : Assigned I m.tag m.edge

theorem Leads.Canonical.matching (rows : t.Canonical I)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (m : z∈I.eventSet) (fin : z.tag=.finite) :
    ∃ v,t.lookup z=some v ∧ v.tag=z ∧ v.Valid I t := by
  obtain ⟨⟨a,ma,xa⟩,b,mb,xb⟩ := (finite_member ok gp ex true fin).mp m
  have rev : GeneralPosition (I.right.toFinset∪I.left.toFinset : Finset Point) := by
    rw [Finset.union_comm]
    exact gp
  obtain ⟨aa,ax⟩ := proper_edge gp ex ma xa ((upperHull_iff_graph_or_ray _).mpr (.inl ⟨b,mb,xb⟩))
  obtain ⟨bb,bx⟩ := proper_edge rev (Disjoint.symm ex) mb xb
    ((upperHull_iff_graph_or_ray _).mpr (.inl ⟨a,ma,xa⟩))
  have asn := RequestQueue.partner_spec ok gp ex m
  have s := asn.2.1
  rw [fin] at s
  obtain ⟨al,ar,ah,l₁,r₁,hl,hr⟩ := bracket_edge rows.left aa ax
  obtain ⟨bl,br,bh,l₂,r₂,kl,kr⟩ := bracket_edge rows.right bb bx
  obtain ⟨cl,cr,ch,l₃,r₃,sl,sr⟩ := bracket_edge rows.visible asn.1 s
  refine ⟨⟨z,(al,ar),(bl,br),(cl,cr)⟩,?_,rfl,m,fin,⟨l₁,r₁,?_,?_,?_⟩,⟨l₂,r₂,?_,?_,?_⟩,
    l₃,r₃,?_⟩
  · simp [Leads.lookup,Leads.drop,Leads.make,ah,bh,ch]
  · change Adjacent _ al.point ar.point
    rwa [hl,hr]
  · change z.point.1∈Ioo al.point.1 ar.point.1
    rwa [hl,hr]
  · change z.point.2=edgeHeight al.point ar.point z.point.1
    rw [hl,hr]
    exact xa.2
  · change Adjacent _ bl.point br.point
    rwa [kl,kr]
  · change z.point.1∈Ioo bl.point.1 br.point.1
    rwa [kl,kr]
  · change z.point.2=edgeHeight bl.point br.point z.point.1
    rw [kl,kr]
    exact xb.2
  · change Assigned I z (cl.point,cr.point)
    rw [sl,sr]
    exact asn

end Matching

end Startup

end DCH.Merger.Physical.PaperReplace
