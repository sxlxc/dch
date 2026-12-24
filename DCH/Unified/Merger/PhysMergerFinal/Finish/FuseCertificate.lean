module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseIndex
public import DCH.Unified.Merger.PhysMergerFinal.Border.Pair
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
namespace Fuse
open DisjointCoreCreate
open Relabel (loc)
variable {x dst : Data} {root : ℕ} {h g base : Heap} {tab : IncidentTable}
  {u v : Loc} {d b : Bool} {z : SiteData} {e : BoundRec} {q : Line}

namespace Relabeled
variable (a : Relabeled x dst)

variable {I J : Inputs} {τ : Params} {K : Finset Point} {name : Name}

theorem crossing {o : OwnerRec} (m : atCrossing τ J b z o) :
    atCrossing τ J b (Incident.site a.tags z) (Incident.owner a.tags o) := by
  obtain ⟨nil,col,left,right,l,r,same,⟨kl,ll,line,has,edge,at_⟩,
    ⟨kr,rr,q,hq,eq,pos⟩,lo,hi⟩ := m
  refine ⟨by simp [Incident.site,nil],col,congrArg (loc a.tags) left,congrArg (loc a.tags) right,
    l,r,same,⟨kl,ll,Incident.line a.tags line,?_,edge,at_⟩,
    ⟨kr,rr,Incident.line a.tags q,?_,eq,pos⟩,lo,hi⟩
  · simp [Incident.site,Incident.bound,show z.lo.line = some line from has]
  simp [Incident.site,Incident.bound,show z.hi.line = some q from hq]

theorem owner_edges (x : Data) (τ : Params) (tags : Relabel.Links) :
    ((x.both.map (Incident.site tags)).filterMap SiteData.owner).map (OwnerRec.edge τ) =
      (x.both.filterMap SiteData.owner).map (OwnerRec.edge τ) := by
  generalize x.both = zs
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    cases p : z.owner <;> simp only [List.map_cons,List.filterMap_cons,Incident.site,p,
      Option.map_some,Option.map_none,ih]
    rfl

include a
theorem certify (marks : DisjointCoreBack.Marks dst) (vacant : x.Unanchored)
    (old : BareLogical x I K name)
    (geometry : ∀ᶠ t in levels, ∀ d, Tracked dst (painted t I K) t d ∧
      History.Paired t (painted t I K) dst d) :
    ∀ᶠ t in levels, BareCertificate t (painted t I K) dst := by
  filter_upwards [geometry,old.geometry,marks.owners,marks.bracket_at]
    with t track past owners brackets
  obtain ⟨pad,cert,_⟩ := past
  refine ⟨?_,?_,?_,.inr (a.free vacant),?_⟩
  · intro b
    obtain ⟨m,⟨pair⟩⟩ := track b
    refine ⟨m.source,m.valid,m.active,m.apart,owners b,marks.pool b,
      m.strict,brackets b,?_,?_,?_⟩
    · rw [a.archive]
      intro s ms
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp ms
      exact (cert.directions b).polarity z mz
    · rw [a.archive]
      intro s ms o mo
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp ms
      obtain ⟨v,mv,rfl⟩ := Option.map_eq_some_iff.mp mo
      exact a.crossing ((cert.directions b).crossings z mz v mv)
    exact (Border.pair_history (pad.legal.side_canonical (!b))
      (pad.legal.side_canonical b) pair).2
  · rw [a.hull,List.map_map];exact cert.hull
  · rw [a.both,owner_edges];exact cert.bridges
  rw [a.both]
  intro s ms o mo
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp ms
  obtain ⟨v,mv,rfl⟩ := Option.map_eq_some_iff.mp mo
  exact cert.sources z mz v mv

theorem logical {gone : List Cut} (p : a.Retained gone) (safe : SafeLines x gone)
    (st : Chord.State dst root h) (marks : DisjointCoreBack.Marks dst)
    (vacant : x.Unanchored) (none : ∀ b i d, x.jump b i d = .none)
    (old : BareLogical x I K name)
    (geometry : ∀ᶠ t in levels, ∀ d, Tracked dst (painted t I K) t d ∧
      History.Paired t (painted t I K) dst d) :
    BareLogical dst I K name := by
  refine ⟨old.legal,?_,?_,?_,st.length,?_,?_,a.index old.index,
    a.oriented p safe old,a.certify marks vacant old geometry⟩
  · intro b;rw [a.lane,List.map_map];exact old.sources b
  · intro q mq
    obtain ⟨v,mv,point,addr⟩ := old.names _ mq
    rw [a.lane]
    exact ⟨_,List.mem_map_of_mem mv,point,addr⟩
  · obtain ⟨l,m,n,u,v,w,free,mem,eq⟩ := old.publicOrder
    rw [a.hull_addresses,a.hull]
    exact ⟨l,m,n,loc a.tags u,v,w,free,List.mem_map_of_mem mem,eq⟩
  · rw [a.mass];exact old.capacity
  intro b i d j jump
  rw [a.jump,none] at jump
  contradiction

end Relabeled
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
