module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Polarity
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Confined
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SpineFront.Lineage
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {mid : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out}
variable {q z : Loc} {d dir : Bool} {τ : Params} {o : OwnerRec} {i j : ℕ} {x : Data}
open Set
open Launch (oldInner edited family)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {A B : Inputs} {graph : Heap} {e : Point}

theorem safe_arc (w : Work root I J K G u b flip p xs h f src out)
    (g : Graph w.x root graph) (c : Certificate τ A w.x) (legal : A.Legal)
    (now : ∀ d, ChainAt (w.data.lane d) τ (side B d))
    (shrink : ∀ d, upperClosure (side B d) ⊆ upperClosure (side A d))
    (own : o ∈ owners w.x) (safe : o ∉ damageOwners w.x w.lo w.a.pivot w.hi)
    (mv : o.src dir ∈ w.data.lane d) (md : o.dst dir ∈ w.x.lane d)
    (me : e ∈ B.equalities) :
    e.1 ∉ Ioo (min ((o.src dir).eval τ).1 ((o.dst dir).eval τ).1)
      (max ((o.src dir).eval τ).1 ((o.dst dir).eval τ).1) := by
  have adj := (owner_span g c.bare legal own).1
  obtain ⟨s,n,owner⟩ := List.mem_filterMap.mp own
  obtain ⟨opp,can⟩ := c.sources _ n o owner
  obtain ⟨b,mz⟩ : ∃ b, s ∈ w.x.archive b := by
    rcases List.mem_append.mp n with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mz
  obtain ⟨_,l,a,_⟩ := ((g.resident b).rows i hi).2.2.2.2 o owner
  have old (v : Loc) (mem : v ∈ w.x.all) : v ∈ w.x.lane v.side := by
    obtain ⟨_,_,hit,_⟩ := locate_node g mem
    exact List.mem_of_getElem? hit
  have before (v : Loc) (mem : v ∈ w.x.all) : v.eval τ ∈ side A v.side := by
    rw [side,List.mem_toFinset,← (c.directions _).source]
    exact List.mem_map_of_mem (old v mem)
  have use (v : Loc) (d) (mem : v ∈ w.data.lane d) : v.eval τ ∈ side B d := by
    rw [← (now d).full,List.mem_toFinset]
    exact List.mem_map_of_mem mem
  have arc := protect can (by rw [union_sides A opp];exact adj) (before _ l) (before _ a)
    (use _ _ (retained w (old _ l) (contact_ne own safe false)))
    (use _ _ (retained w (old _ a) (contact_ne own safe true)))
    (shrink _) (shrink _) (hull_of_side me _) (hull_of_side me _)
  have eq := lane_side g md
  cases dir
  · apply arc.1;rw [show o.left.side = d from eq];exact use _ _ mv
  apply arc.2;rw [show o.right.side = d from eq];exact use _ _ mv

theorem protected_arcs (actual : Built w) (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, Protected w.data τ (painted τ J G) := by
  obtain ⟨_,_,post⟩ := w.post.slab
  obtain ⟨_,g⟩ := (frontSource w.post).graph
  filter_upwards [post.logical.geometry,w.ordered] with τ old order
  obtain ⟨pad,c,_⟩ := old
  obtain ⟨ctx,_⟩ := order
  have now : ∀ d, ChainAt (w.data.lane d) τ (side (painted τ J G) d) := ctx.chains
  have shrink (d : Bool) : upperClosure (side (painted τ J G) d) ⊆
      upperClosure (side (painted τ I K) d) := by
    by_cases eq : d = b
    · subst d;exact ctx.fr.shrink
    have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    subst d
    rw [←(now _).full,w.post.model.other,(c.directions _).source]
  intro e me d i j dir hi hj arc
  obtain ⟨o,m,off,left,right,mem⟩ := jump_owner actual edit hi hj arc
  rw [left,right]
  exact safe_arc w g c pad.legal now shrink m off (left ▸ List.getElem_mem hi) mem me

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
