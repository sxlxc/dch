module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveTargets
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveInterval
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open TwoPhaseEngine DisjointCoreTwoPhase
open Refine Overlay CertRefine PhysMergerStep
open Exchange Historical
namespace ArchiveNames
variable {x : Data} {b : Bool} {τ : Params} {S T : Finset Point}
  {H : Finset Shortcut} {tab : CandidateTable S} {r : Exchange.Record tab T H}
  {z : SiteData} {u v : Loc} {l : Line} {e : BoundRec} {vs : List Loc}


open DisjointCoreCreate (Boundaries)
variable {I J : Inputs} {K : Finset Point} {h : Heap} {n : ℕ} {f : Name}

theorem lane (cert : BareCertificate τ J x) (dis : Disjoint J.left.toFinset J.right.toFinset)
    (m : u ∈ x.all) (pt : u.eval τ ∈ upperVertices (J.side b).toFinset) :
    u ∈ x.lane b := by
  have here := upperVertices_subset _ pt
  have off : u ∉ x.lane (!b) := by
    intro bad
    have h := List.mem_map_of_mem (f:=Loc.eval τ) bad
    rw [(cert.directions _).source] at h
    cases b
    · exact Finset.disjoint_left.mp dis here (List.mem_toFinset.mpr h)
    exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr h) here
  cases b <;> simp only [Data.all,List.mem_append,Bool.not_false,Bool.not_true] at m off ⊢ <;> tauto

theorem old_end (cert : BareCertificate τ J x) (dis : Disjoint J.left.toFinset J.right.toFinset)
    (graph : Graph x n h) (logic : BareLogical x I K f) (clean : Boundaries x)
    (m : z ∈ x.archive b) (me : e ∈ [z.lo,z.hi]) (ve : e.vertex ∈ x.lane b) (stored : e.stored x h)
    {d : Bool} {a : SiteEnd (J.side b).toFinset (J.side (!b)).toFinset H}
    (match_ : e.matches τ d a) : EndAt x b e := by
  have bare := clean _ _ m _ me
  cases a with
  | equality =>
    obtain ⟨kind,_,l,ml,adj,_⟩ := match_
    obtain ⟨one,two,_⟩ := stored.2.2 _ ml
    refine .inl ⟨ve,kind,?_⟩
    intro u mu
    cases Option.some.inj ((show e.line = some l from ml).symm.trans mu)
    exact ⟨lane cert dis one adj.1,lane cert dis two adj.2.1,bare.bare kind l ml⟩
  | selected =>
    obtain ⟨kind,_,l,ml,adj,_,v,mv,_⟩ := match_
    obtain ⟨one,two,_,src,_⟩ := stored.2.2 _ ml
    refine .inr ⟨kind,⟨ve,?_⟩,?_⟩
    · intro u mu
      cases Option.some.inj ((show e.line = some l from ml).symm.trans mu)
      exact ⟨lane cert dis one adj.1,lane cert dis two adj.2.1⟩
    intro u mu
    cases Option.some.inj ((show e.line = some l from ml).symm.trans mu)
    exact ⟨_,mv,SweepNames.oldRoute (List.nodup_cons.mp graph.unique).2 bare kind ml src mv
      (logic.oriented _ _ m _ me kind _ ml _ mv)⟩

theorem old_bare (graph : Graph x n h) (logic : BareLogical x I K f) (clean : Boundaries x)
    (m : z ∈ x.archive b) (own : z.owner = none) : Referenced x b z := by
  obtain ⟨t,cert,pad,⟨pair⟩⟩ :=
    (logic.cert.and ((TieBookWrapper.padded logic.legal K).and (History.from_bare logic (!b)))).exists
  rw [Bool.not_not] at pair
  have mz : z ∈ History.plain x b := List.mem_filter.mpr ⟨Data.mem_serial.mpr m,by simp [own]⟩
  obtain ⟨r,_,corr⟩ := SpineCore.Seek.row_of pair.ordinary mz
  obtain ⟨_,lo,hi⟩ := Scrubbing.site_old graph
    (show z ∈ x.both by cases b;exact List.mem_append_left _ m;exact List.mem_append_right _ m)
  obtain ⟨pre,post,eq,left,right⟩ := logic.index.span b _ m own
  refine ⟨(cert.directions b).polarity _ m,?_,
    old_end cert pad.apart graph logic clean m List.mem_cons_self ?_ lo corr.low,
    old_end cert pad.apart graph logic clean m (by simp) ?_ hi corr.high,(graph.resident b).keyOrder z m⟩
  · rw [eq]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  · rw [eq,List.append_assoc]
    exact List.mem_append_right _ (List.mem_of_mem_head? left)
  rw [eq]
  exact List.mem_append_left _ (List.mem_of_mem_getLast? right)

theorem old (graph : Graph x n h) (logic : Logical x I K f) (clean : Boundaries x)
    (m : z ∈ x.archive b) (own : z.owner = none) : Referenced x b z :=
  old_bare graph logic.bare clean m own

end ArchiveNames

end DCH.Unified.Merger.PhysMergerFinal.Finish
