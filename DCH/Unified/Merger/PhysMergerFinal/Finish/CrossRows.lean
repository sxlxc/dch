module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveDossier
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteResident
import Mathlib.Tactic

/-! Owner records retain just two bare supporting edges, without a splitter. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate SpineCore DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

open DisjointCoreCreate.Relabel
namespace ArchiveNames
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z y : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}
  {tab : IncidentTable} {j : Fin 10} {o : OwnerRec}

variable {e : BoundRec} {l : Line} {tags : Links} {w : Data}

structure Edge (x : Data) (e : BoundRec) : Prop where
  kind : e.kind = .equality
  vertex : e.vertex ∈ x.all
  edge : ∀ l ∈ e.line, l.a ∈ x.all ∧ l.b ∈ x.all ∧
    l.hitA = none ∧ l.hitB = none ∧ l.route = none

structure Crossing (x : Data) (z : SiteData) : Prop where
  low : Edge x z.lo
  high : Edge x z.hi
  inner : z.inner = []
  keys : z.keys = []
  owners : ∀ o ∈ z.owner, o.left ∈ x.all ∧ o.right ∈ x.all ∧ o.leftSrc ∈ x.all ∧ o.rightSrc ∈ x.all

theorem Edge.refresh (a : Edge x e) (layout : w.all = x.all.map (loc tags)) :
    Edge w (Incident.bound tags e) := by
  refine ⟨a.kind,?_,?_⟩
  · rw [layout];exact List.mem_map_of_mem a.vertex
  intro q mq
  obtain ⟨l,ml,rfl⟩ := Option.map_eq_some_iff.mp mq
  obtain ⟨u,v,ha,hb,rt⟩ := a.edge l ml
  rw [layout]
  exact ⟨List.mem_map_of_mem u,List.mem_map_of_mem v,by simp [Incident.line,ha],
    by simp [Incident.line,hb],rt⟩

theorem Crossing.refresh (a : Crossing x z) (layout : w.all = x.all.map (loc tags)) :
    Crossing w (Incident.site tags z) := by
  refine ⟨a.low.refresh layout,a.high.refresh layout,by simp [Incident.site,a.inner],a.keys,?_⟩
  intro q mq
  obtain ⟨u,mu,rfl⟩ := Option.map_eq_some_iff.mp mq
  obtain ⟨m,n,p,q⟩ := a.owners u mu
  rw [layout]
  exact ⟨List.mem_map_of_mem m,List.mem_map_of_mem n,List.mem_map_of_mem p,List.mem_map_of_mem q⟩

theorem Crossing.tip (a : Crossing x z) (hi : Bool) : Edge x (z.endAt hi) := by
  cases hi
  · exact a.low
  exact a.high

theorem Crossing.refs (a : Crossing x z) : Indexing.Pointers x z := by
  refine ⟨?_,a.owners⟩
  intro hi _ ml
  obtain ⟨u,v,ha,hb,rt⟩ := (a.tip hi).edge _ ml
  exact ⟨u,v,.inl ⟨rt,by simp [ha]⟩,by simp [hb]⟩

theorem Crossing.clean (a : Crossing x z) (m : e ∈ [z.lo,z.hi]) :
    e.kind = .equality ∧ CleanBound (x.lane d) e := by
  have good : Edge x e := by
    rcases List.mem_cons.mp m with rfl|m
    · exact a.low
    rw [List.mem_singleton.mp m];exact a.high
  exact ⟨good.kind,fun _ _ ml => (good.edge _ ml).2.2,
    fun bad => Kind.noConfusion (good.kind.symm.trans bad)⟩

theorem Crossing.facts (a : Crossing x z) (own : z.owner ≠ none) : GraphRows.SiteFacts x d z := by
  refine ⟨⟨fun i => (a.tip i).vertex,a.refs.edge,?_,fun _ => a.inner,
    fun h => (own h).elim⟩,a.owners,?_,?_⟩
  · exact fun i bad => Kind.noConfusion ((a.tip i).kind.symm.trans bad)
  · rw [a.keys,a.inner];exact .nil
  rw [a.inner];exact List.nil_sublist _

end ArchiveNames
end DCH.Unified.Merger.PhysMergerFinal.Finish
