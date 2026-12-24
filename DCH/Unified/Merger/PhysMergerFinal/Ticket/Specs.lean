module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Answer
import Mathlib.Tactic

/-! A clipped bridge search yields the job locators and bypass arcs. Their addresses determine the same endpoints throughout the perturbation filter. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open scoped Classical
set_option maxHeartbeats 800000


open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row bit)
open GuardWindowBridge Schedule CrossingWire DisjointCoreBack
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

theorem locate (m : v ∈ x.all) : ∃ d, v ∈ x.lane d := by
  rcases List.mem_append.mp m with m|m
  · exact ⟨false,m⟩
  exact ⟨true,m⟩

theorem same_node (lane : ∀ d, SpineFront.LaneRows h d (x.lane d))
    (tag : ∀ d, DisjointCoreWindow.TaggedLane.Tagged h (x.lane d) (x.jump d))
    (mv : v ∈ x.all) (mc : c ∈ x.all) (eq : v.node = c.node) : v = c := by
  obtain ⟨d,a⟩ := locate mv
  obtain ⟨d',b⟩ := locate mc
  by_cases e : d = d'
  · subst d'
    apply List.inj_on_of_nodup_map (lane d).unique a b
    obtain ⟨_,lk,addr⟩ := lane_node (tag d) a
    obtain ⟨_,lk',addr'⟩ := lane_node (tag d) b
    rw [eq] at lk
    obtain rfl := Option.some.inj (lk.symm.trans lk')
    exact Word.ptr.inj (addr.symm.trans addr')
  have ne : d = !d' := by cases d <;> cases d' <;> first | rfl | contradiction
  subst d
  exact (different lane tag a b eq).elim

def OppositeEnds (z : CrossingWire.Item) (τ : Params) (l r : Loc) :=
  l.side = z.edges.source.side ∧ r.side = !l.side ∧
    (l.eval τ).1 < z.event.query.z.evalX τ ∧ z.event.query.z.evalX τ < (r.eval τ).1

theorem choose_contact (valid : Schedule.Valid h pool es item) (where_ : Located x item τ) :
    ∃ (d : Bool) (l r : List Loc) (a b : Loc), Position x item d l r ∧
      a ∈ l ∧ b ∈ r ∧ contacts item = some (a.node,b.node) ∧
      (a.eval τ).1 < item.query.z.evalX τ ∧ item.query.z.evalX τ < (b.eval τ).1 := by
  obtain ⟨d,l,r,left,right,pos,eq,lo,hi⟩ := where_
  obtain ⟨i,bi,j,bj,pair⟩ := answer valid
  have li : i < l.length := by rw [eq] at bi;simpa [ask,model] using bi
  have rj : j < r.length := by rw [eq] at bj;simpa [ask,model] using bj
  refine ⟨d,l,r,l[i],r[j],pos,List.getElem_mem li,List.getElem_mem rj,?_,
    lo _ (List.getElem_mem li),hi _ (List.getElem_mem rj)⟩
  rw [pair,eq]
  simp [ask,atAddr,li,rj]

theorem chosen {base : Heap} (lane : ∀ d, SpineFront.LaneRows h d (x.lane d))
    (tag : ∀ d, DisjointCoreWindow.TaggedLane.Tagged h (x.lane d) (x.jump d))
    (src : z.edges.source ∈ x.all) (dst : z.edges.target ∈ x.all)
    (first : z.event.row 0 = .ptr z.edges.source.node)
    (last : z.event.row 1 = .ptr z.edges.target.node)
    (valid : Schedule.Valid base pool es z.event) (where_ : Located x z.event τ) :
    ∃ a : JobSpec x z, OppositeEnds z τ a.left a.right := by
  obtain ⟨d,L,R,l,r,pos,ml,mr,answer,lo,hi⟩ := choose_contact valid where_
  obtain ⟨i,first',left⟩ := pos.left
  obtain ⟨j,last',right⟩ := pos.right
  obtain rfl := Word.ptr.inj (first'.symm.trans first)
  obtain rfl := Word.ptr.inj (last'.symm.trans last)
  obtain ⟨a,wa,s1,s2⟩ := west_arc left ml
  obtain ⟨b,eb,t1,t2⟩ := east_arc right mr
  have west := left.sub.subset ml
  have east := right.sub.subset mr
  obtain ⟨u,mu,ue⟩ := left.mem
  have uv := same_node lane tag (inAll mu) src ue
  have ls := (lane_side (lane _) west).1
  have rs := (lane_side (lane _) east).1
  have ss := (lane_side (lane _) mu).1
  rw [uv] at ss
  refine ⟨⟨l,r,a,b,answer,⟨wa,eb,s1,s2,t1,t2⟩,?_⟩,ls.trans ss.symm,rs.trans (congrArg Bool.not ls.symm),lo,hi⟩
  change [l,r,z.edges.source,z.edges.target] ⊆ x.all
  simp [List.cons_subset,src,dst,inAll west,inAll east]

theorem fixed_job {base : Heap} (lane : ∀ d, SpineFront.LaneRows h d (x.lane d))
    (tag : ∀ d, DisjointCoreWindow.TaggedLane.Tagged h (x.lane d) (x.jump d))
    (src : z.edges.source ∈ x.all) (dst : z.edges.target ∈ x.all)
    (first : z.event.row 0 = .ptr z.edges.source.node)
    (last : z.event.row 1 = .ptr z.edges.target.node)
    (valid : Schedule.Valid base pool es z.event)
    (located : ∀ᶠ τ in levels, Located x z.event τ) :
    ∃ a : JobSpec x z, ∀ᶠ τ in levels, OppositeEnds z τ a.left a.right := by
  have each := fun {t} => chosen (τ:=t) lane tag src dst first last valid
  obtain ⟨_,at_⟩ := located.exists
  obtain ⟨a,_⟩ := each at_
  refine ⟨a,?_⟩
  filter_upwards [located] with t pos
  obtain ⟨b,order⟩ := each pos
  obtain ⟨same,dst⟩ := Prod.mk.inj (Option.some.inj (a.pair.symm.trans b.pair))
  have l : a.left = b.left := same_node lane tag (a.members List.mem_cons_self) (b.members List.mem_cons_self) same
  have r : a.right = b.right := same_node lane tag (a.members (.tail _ List.mem_cons_self)) (b.members (.tail _ List.mem_cons_self)) dst
  rw [l,r];exact order

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
