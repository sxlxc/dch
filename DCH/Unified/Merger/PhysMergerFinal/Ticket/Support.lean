module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Solved
import Mathlib.Tactic

/-! A transverse crossing supplies a supporting edge of the full union. Both endpoints survive the two cuts, so uniqueness forces the searched-for contacts to be exactly those endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open scoped Classical
set_option maxHeartbeats 800000


open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row bit)
open GuardWindowBridge Schedule DisjointCoreBack
open DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open SymbolicBridgeSearch (directionSym_chain_agrees symBridgeTarget_of_eval symBridgeLoop_final_valid)
open MergerBands
open MergerReplace.Search (model atAddr)
open Bridge (Left Right Position Located ask)
variable {x : Data} {h : Heap} {pool : Finset Point} {b : Bool}
  {v c l r : Loc} {item : Event} {lane : List Loc}
  {A : Inputs} {τ : Params} {q : Edges} {H : Finset Shortcut}
  {k : ℕ} {z : CrossingWire.Item}

open DisjointCoreWindow (TaggedLane.Tagged)
open Filter
variable {es : Entries}

open Bridge (align vals piece)
open MergerReplace.Search (node)
variable {answer : SearchResult} {L R : List Loc} {S T : Finset Point}

theorem supports {s t p q : Point}
    (h : BridgeEvent S T s t p q)
    (east : ∃ u ∈ S, p.1 < u.1)
    (west : ∃ v ∈ T, v.1 < q.1) :
    ∃ a c : Point, Adjacent (upperVertices (S ∪ T : Finset Point)) a c ∧
      a ∈ S ∧ c ∈ T ∧ a.1 ≤ p.1 ∧ q.1 ≤ c.1 := by
  obtain ⟨u,mu,lt⟩ := east
  obtain ⟨v,mv,gt⟩ := west
  cases h with
  | transverse _ _ _ a b x y z w ord _ =>
    obtain ⟨i,j,edge,mi,mj,le,ge,_⟩ := transverse_sources a b x y z w ord
    exact ⟨i,j,edge,mi,mj,le,ge⟩
  | leftRay _ _ _ _ _ first _ => exact (gt.not_ge (first v mv)).elim
  | rightRay _ _ _ _ _ last _ => exact (lt.not_ge (last u mu)).elim
  | gap _ _ _ last _ => exact (lt.not_ge (last u mu)).elim

theorem contact_of_edge {U V : Finset Point} {s t : Point}
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) s t)
    (sub : U ⊆ S) (sub' : V ⊆ T) (ms : s ∈ U) (mt : t ∈ V) :
    BridgeContacts U V s t (edgeSlope s t) := by
  have meet := dual_eq_slope edge.2.2.1
  refine ⟨ms,mt,meet,fun p mp => ?_,fun p mp => ?_⟩
  · exact (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge p
      (subset_upperClosure _ (Finset.mem_union_left T (sub mp))))
  rw [←meet]
  exact (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge p
    (subset_upperClosure _ (Finset.mem_union_right S (sub' mp))))

theorem Solved.contacts {a c : PointerBridgeSearch.Links} {u v : Point} {s : ℝ}
    (sol : Solved z.event answer τ)
    (spec : JobSpec x z)
    (rows : ∀ d, SpineFront.LaneRows h d (x.lane d))
    (tag : ∀ d, DisjointCoreWindow.TaggedLane.Tagged h (x.lane d) (x.jump d))
    (left : Left (x.lane b) L z.edges.source.node)
    (right : Right (x.lane (!b)) R z.edges.target.node)
    (chain : ChainAt (x.lane b) τ S) (other : ChainAt (x.lane (!b)) τ T)
    (eq : z.event.query = ask L R a c z.event.query.z z.event.query.sep)
    (lo : ∀ v ∈ L, (v.eval τ).1 < z.event.query.z.evalX τ)
    (hi : ∀ v ∈ R, z.event.query.z.evalX τ < (v.eval τ).1)
    (hit : BridgeContacts (vals L τ).toFinset (vals R τ).toFinset u v s)
    (triple : NoThreeCollinear (S ∪ T : Finset Point)) :
    spec.left.eval τ = u ∧ spec.right.eval τ = v := by
  have west : ∀ x ∈ (vals L τ).toFinset, x.1 < z.event.query.z.evalX τ := by simpa [vals] using lo
  have east : ∀ x ∈ (vals R τ).toFinset, z.event.query.z.evalX τ < x.1 := by simpa [vals] using hi
  have l := piece chain left.sub
  have r := piece other right.sub
  obtain ⟨j,hj,ej⟩ := l.search.all u ((l.vertices u).mp ((l.inputs u).mpr hit.mem_left))
  obtain ⟨k,hk,ek⟩ := r.search.all v ((r.vertices v).mp ((r.inputs v).mpr hit.mem_right))
  have exact_ : BridgeContacts (vals L τ).toFinset (vals R τ).toFinset
      (l.search.node j).point (r.search.node k).point s := by rwa [ej,ek]
  have st : z.event.query.start.Valid z.event.query.A.length z.event.query.B.length j k := by
    simp only [BaseChain.search,vals,List.length_map] at hj hk
    rw [eq]
    simp [ask,model,SearchPosition.Valid,Window.Inside]
    omega
  have exit := (sol.geometry l.search r.search (by rw [eq];exact align l)
    (by rw [eq];exact align r) west east sol.den exact_ st).2
  have same := hit.eq_of_noThree exit (fun _ m _ n => (west _ m).trans (east _ n))
    (Finset.union_subset_union (vals_sub chain left.sub) (vals_sub other right.sub)) triple
  obtain ⟨lEq,rEq⟩ := Prod.mk.inj (Option.some.inj (spec.pair.symm.trans sol.pair))
  have lb := sol.left
  have rb := sol.right
  rw [eq] at lb rb lEq rEq same
  simp [ask,model] at lb rb
  simp [ask,atAddr,lb,rb] at lEq rEq
  have sameL := same_node (v:=spec.left) rows tag (spec.members List.mem_cons_self)
    (inAll (left.sub.subset (List.getElem_mem lb))) lEq
  have sameR := same_node (v:=spec.right) rows tag (spec.members (.tail _ List.mem_cons_self))
    (inAll (right.sub.subset (List.getElem_mem rb))) rEq
  rw [sameL,sameR]
  simpa [ask,model,node,lb,rb,Loc.eval] using same

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
