module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Support
public import DCH.Unified.Merger.TieBookWrapper.Padding
import Mathlib.Tactic

/-! Both final contacts of every crossing search form a bridge in the exact merged upper hull. -/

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

variable {I : Inputs}

theorem sides (A : Inputs) (b : Bool) :
    (A.side b).toFinset ∪ (A.side (!b)).toFinset = A.points := by
  cases b
  · rfl
  exact Finset.union_comm _ _

theorem mixed {u v : Point} (pad : TieBookWrapper.Padded I A)
    (adj : Adjacent (upperVertices ((A.side b).toFinset ∪ (A.side (!b)).toFinset : Finset Point)) u v)
    (mu : u ∈ (A.side b).toFinset) (mv : v ∈ (A.side (!b)).toFinset) :
    (u,v) ∈ (initialBridges A.left A.right).1 := by
  rw [sides] at adj
  refine (initialBridges_correct _ pad.legal _ _).mpr ⟨adj,?_⟩
  have sep := Finset.disjoint_left.mp pad.apart
  cases b
  · have nv : v ∉ A.left := fun m => sep (List.mem_toFinset.mpr m) mv
    simp [chooseSide,nv,Inputs.side]
    exact fun m => sep mu (List.mem_toFinset.mpr m)
  have hv : v ∈ A.left := List.mem_toFinset.mp mv
  simp [chooseSide,hv,Inputs.side]
  exact fun m => sep (List.mem_toFinset.mpr m) mu

theorem actual (sol : Solved z.event answer τ)
    (spec : JobSpec x z)
    (rows : ∀ d, SpineFront.LaneRows h d (x.lane d))
    (tag : ∀ d, DisjointCoreWindow.TaggedLane.Tagged h (x.lane d) (x.jump d))
    (src : z.edges.source ∈ x.all) (dst : z.edges.target ∈ x.all)
    (first : z.event.row 0 = .ptr z.edges.source.node)
    (last : z.event.row 1 = .ptr z.edges.target.node)
    (chain : ∀ d, ChainAt (x.lane d) τ (A.side d).toFinset)
    (loc : Located x z.event τ)
    (geo : Geometry z.edges τ A spec.left spec.right)
    (canonical : OwnerRec.canonical τ A ⟨0,spec.left,spec.right,z.edges.source,z.edges.target⟩)
    (pad : TieBookWrapper.Padded I A) :
    (spec.left.eval τ,spec.right.eval τ) ∈ (initialBridges A.left A.right).1 := by
  obtain ⟨d,L,R,a,c,pos,eq,lo,hi⟩ := loc
  obtain ⟨i,first',left⟩ := pos.left
  obtain ⟨j,last',right⟩ := pos.right
  obtain rfl := Word.ptr.inj (first'.symm.trans first)
  obtain rfl := Word.ptr.inj (last'.symm.trans last)
  obtain ⟨z',mz,eq'⟩ := left.mem
  have ze := same_node rows tag (inAll mz) src eq'
  have direction := (lane_side (rows _) mz).1
  rw [ze,←geo.side] at direction
  subst d
  obtain ⟨e,f,_,source,target,_⟩ := geo.crossing
  change spec.right.side = !spec.left.side ∧
    BridgeEvent (A.side spec.left.side).toFinset (A.side spec.right.side).toFinset
      (spec.left.eval τ) (spec.right.eval τ) (z.edges.source.eval τ) (z.edges.target.eval τ)
    at canonical
  obtain ⟨other,ev⟩ := canonical
  rw [other] at ev
  obtain ⟨u,v,edge,mu,mv,le,ge⟩ := supports ev
    ⟨e.r,upperVertices_subset _ e.edge.2.1,by rw [source];exact e.edge.2.2.1⟩
    ⟨f.l,upperVertices_subset _ f.edge.1,by rw [target];exact f.edge.2.2.1⟩
  have hit := contact_of_edge edge (vals_sub (chain _) left.sub)
    (vals_sub (chain _) right.sub) (include_left rows tag src (chain _) left mu le)
    (include_right rows tag dst (chain _) right mv ge)
  obtain ⟨sl,sr⟩ := sol.contacts spec rows tag left right (chain _) (chain _) eq lo hi hit
    (by rw [sides];exact pad.general.triples)
  rw [sl,sr]
  exact mixed pad edge mu mv

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
