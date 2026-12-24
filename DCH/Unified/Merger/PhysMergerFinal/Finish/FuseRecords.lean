module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseLabels
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPorts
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

def table (tab : IncidentTable) (w : Loc) : IncidentRec :=
  if p : ∃ v ∈ x.all, loc a.tags v = w then tab p.choose else tab w

theorem mem_all (m : v ∈ x.all) : loc a.tags v ∈ dst.all := by
  rw [a.all]
  exact List.mem_map_of_mem m

theorem injective (graph : Graph x root base) (mu : u ∈ x.all) (mv : v ∈ x.all)
    (eq : loc a.tags u = loc a.tags v) : u = v :=
  Indexing.graph_inj graph mu mv (by exact (congrArg Loc.addr eq : (loc a.tags u).addr = _))

theorem read (graph : Graph x root base) (m : v ∈ x.all) :
    a.table tab (loc a.tags v) = tab v := by
  have p : ∃ w ∈ x.all, loc a.tags w = loc a.tags v := ⟨_,m,rfl⟩
  rw [table,dite_eq_left p,a.injective graph p.choose_spec.1 m p.choose_spec.2]

theorem records (graph : Graph x root base) (tab : IncidentTable) :
    dst.all.map (fun v => (a.table tab v).addr) = x.all.map (fun v => (tab v).addr) := by
  rw [a.all,List.map_map]
  exact List.map_congr_left (fun _ m => congrArg IncidentRec.addr (a.read graph m))

theorem mem_owner {o : OwnerRec} (m : o ∈ owners x) : Incident.owner a.tags o ∈ owners dst := by
  obtain ⟨s,n,p⟩ := List.mem_filterMap.mp m
  unfold owners
  rw [a.both]
  exact List.mem_filterMap.mpr ⟨_,List.mem_map_of_mem n,by simp [Incident.site,p]⟩

theorem pre_owner {w : OwnerRec} (m : w ∈ owners dst) :
    ∃ o ∈ owners x, Incident.owner a.tags o = w := by
  unfold owners at m
  rw [a.both] at m
  obtain ⟨_,n,p⟩ := List.mem_filterMap.mp m
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp n
  obtain ⟨o,mo,e⟩ := Option.map_eq_some_iff.mp p
  exact ⟨_,List.mem_filterMap.mpr ⟨_,ms,mo⟩,e⟩

open Indexing.OwnerPorts

theorem port (o : OwnerRec) (j : Fin 4) :
    vertex j (Incident.owner a.tags o) = loc a.tags (vertex j o) := by
  fin_cases j <;> rfl

theorem contacts (live : LiveGraph x root base g tab) :
    ∀ w ∈ dst.all, OwnerSlots dst w (a.table tab w) := by
  rw [a.all]
  intro w mw
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mw
  rw [a.read live.graph mv]
  apply slots_of
  intro j n
  rw [owner (live.owners _ mv)]
  constructor
  · rintro ⟨o,mo,eq,addr⟩
    exact ⟨_,a.mem_owner mo,by rw [a.port,eq],addr⟩
  rintro ⟨_,mo,eq,addr⟩
  obtain ⟨o,m,rfl⟩ := a.pre_owner mo
  rw [a.port] at eq
  exact ⟨_,m,a.injective live.graph (mem live.graph m _) mv eq,addr⟩

theorem end_mem (graph : Graph x root base) (m : z ∈ x.both) (b : Bool) :
    (z.endAt b).vertex ∈ x.all := by
  have p : ∃ d, z ∈ x.archive d :=
    (List.mem_append.mp m).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
  obtain ⟨d,k⟩ := p
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp k
  obtain ⟨_,l,r,_⟩ := (graph.resident d).rows i lt
  cases b
  · exact l.1
  exact r.1

theorem at_end (b : Bool) (z : SiteData) :
    (Incident.site a.tags z).endAt b = Incident.bound a.tags (z.endAt b) := by
  cases b <;> rfl

theorem exact_origins (live : LiveGraph x root base g tab) :
    Origins.Exact dst (a.table tab) := by
  intro w mw b i
  rw [a.all] at mw
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mw
  rw [a.read live.graph mv,live.origins _ mv,a.both]
  constructor
  · rintro ⟨z,mz,⟨kind,eq⟩,addr⟩
    refine ⟨_,List.mem_map_of_mem mz,?_,addr⟩
    rw [OriginAt,a.at_end]
    exact ⟨kind,congrArg (loc a.tags) eq⟩
  rintro ⟨_,mz,h,addr⟩
  obtain ⟨z,memZ,rfl⟩ := List.mem_map.mp mz
  rw [OriginAt,a.at_end] at h
  exact ⟨_,memZ,⟨h.1,a.injective live.graph (end_mem live.graph memZ b) mv h.2⟩,addr⟩

end Relabeled
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
