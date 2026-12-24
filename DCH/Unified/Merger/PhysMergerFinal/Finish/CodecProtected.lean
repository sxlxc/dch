module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecArcs
import Mathlib.Tactic

/-! Protect each surviving bypass against all current bridge dividers, including both damaged crossings. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Crossing
variable {final done_ : Heap} {ws : Port → Word}
  (w : Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e)

open Start.Bridge MergerBands
open PointerBridgeSearch TaggedBridgeSearch
open SpineFront.Lineage
variable {o : OwnerRec} {dir : Bool} {data : Data} {A B : Inputs} {q : Point}

open Set
theorem protect_arc (model : Forecast x y I J K G b false a lo hi pkt vs)
    (g : Graph x root base) (c : Certificate τ A x) (legal : A.Legal)
    (now : ∀ d, DisjointCoreFront.ChainAt (y.lane d) τ (side B d))
    (shrink : ∀ d, upperClosure (side B d) ⊆ upperClosure (side A d))
    (own : o ∈ DisjointCoreFront.owners x) (safe : o ∉ damageOwners x lo a.pivot hi)
    (mv : o.src dir ∈ y.lane d) (md : o.dst dir ∈ x.lane d)
    (me : q ∈ B.equalities) :
    q.1 ∉ Ioo (min ((o.src dir).eval τ).1 ((o.dst dir).eval τ).1)
      (max ((o.src dir).eval τ).1 ((o.dst dir).eval τ).1) := by
  have adj := (owner_span g c.bare legal own).1
  obtain ⟨s,n,owner⟩ := List.mem_filterMap.mp own
  obtain ⟨opp,can⟩ := c.sources _ n o owner
  obtain ⟨b,mz⟩ : ∃ b, s ∈ x.archive b := by
    rcases List.mem_append.mp n with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mz
  obtain ⟨_,l,a,_⟩ := ((g.resident b).rows i hi).2.2.2.2 o owner
  have old (v : Loc) (mem : v ∈ x.all) : v ∈ x.lane v.side := by
    obtain ⟨_,_,hit,_⟩ := locate_node g mem
    exact List.mem_of_getElem? hit
  have before (v : Loc) (mem : v ∈ x.all) : v.eval τ ∈ side A v.side := by
    rw [side,List.mem_toFinset,← (c.directions _).source]
    exact List.mem_map_of_mem (old v mem)
  have use (v : Loc) (d) (mem : v ∈ y.lane d) : v.eval τ ∈ side B d := by
    rw [← (now d).full,List.mem_toFinset]
    exact List.mem_map_of_mem mem
  have arc := protect can (by rw [union_sides A opp];exact adj) (before _ l) (before _ a)
    (use _ _ (retain model (old _ l) (clear_contact own safe false)))
    (use _ _ (retain model (old _ a) (clear_contact own safe true)))
    (shrink _) (shrink _) (hull_of_side me _) (hull_of_side me _)
  have eq := lane_side g md
  cases dir
  · apply arc.1;rw [show o.left.side = d from eq];exact use _ _ mv
  apply arc.2;rw [show o.right.side = d from eq];exact use _ _ mv



def Guard (y : Data) (h : Heap) (J : Inputs) (G : Finset Point) : Prop :=
  (∀ d, Tagged h (y.lane d) (y.jump d)) ∧
  (∀ d, ∀ v ∈ y.lane d, ∃ row, h.lookup v.addr = some row ∧ row 4 = TieBookWrapper.bit d) ∧
  ∀ᶠ τ in levels, (∀ d, DisjointCoreFront.ChainAt (y.lane d) τ ((painted τ J G).side d).toFinset) ∧
    Protected y τ (painted τ J G)

theorem guarded (model : Forecast x y I J K G b false a lo hi pkt vs)
    (inside : Inside root I J K G u b false p pkt h g x a lo hi)
    (tag : ∀ d, Tagged done_ (y.lane d) (y.jump d))
    (marks : ∀ d, ∀ v ∈ y.lane d, ∃ row, done_.lookup v.addr = some row ∧ row 4 = TieBookWrapper.bit d)
    (safe : ∀ d, ∀ v ∈ y.lane d, Safe x lo a.pivot hi d done_ v) :
    Guard y done_ J G := by
  obtain ⟨_,_,_,live,_⟩ := inside.layout.physical
  refine ⟨tag,marks,?_⟩
  filter_upwards [inside.layout.logical.geometry,model.exact,
    TieBookWrapper.padded inside.call.pivot.2.2.2 G,inside.call.geometry] with τ old now pad step
  obtain ⟨before,cert,_⟩ := old
  have paths (d) : DisjointCoreFront.ChainAt (y.lane d) τ ((painted τ J G).side d).toFinset := by
    have eq := (now d).2.1
    exact ⟨eq.trans (pad.legal.side_canonical d),congrArg List.toFinset eq⟩
  refine ⟨paths,?_⟩
  intro q mq d i j dir hi' hj arc
  obtain ⟨o,m,off,left,right,mem⟩ := bypass_owner model (tag d) (safe d) hi' hj arc
  rw [left,right]
  exact protect_arc model live.graph cert before.legal paths (ticket_shrink step.1) m off
    (left ▸ List.getElem_mem hi') mem mq

theorem Unhooked.guarded {s t : FrontMem}
    (out : Unhooked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e done_) :
    ∃ data, data.lane = y.lane ∧ data.cuts = y.cuts ∧
      Forecast x data I J K G b false a lo hi pkt vs ∧ Guard data done_ J G := by
  obtain ⟨_,_,⟨_,sn,_,_,_,w⟩,_,mask,bl,_⟩ := out.prior
  choose j tag using out.nodes
  let data := { y with jump := j }
  have model : Forecast x data I J K G b false a lo hi pkt vs := by
    refine ⟨w.model.span,w.model.other,w.model.src,w.model.cuts,w.model.retained,?_⟩
    filter_upwards [w.model.exact] with τ exact'
    intro d
    obtain ⟨geom,eq,own⟩ := exact' d
    exact ⟨⟨geom.valid,geom.exactFamily,geom.active,geom.apart,geom.owners,geom.region,
      geom.shrink⟩,eq,own⟩
  refine ⟨data,rfl,rfl,model,Codec.guarded model w.inside tag ?_ ?_⟩
  · exact fun _ _ m => w.marks mask bl m
  exact fun _ _ m => w.safe mask sn bl m

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
