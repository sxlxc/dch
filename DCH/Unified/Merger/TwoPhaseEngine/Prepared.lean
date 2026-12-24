module
public import DCH.Unified.Merger.TwoPhaseEngine.Prepare
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}

open SideQueue Opening RetireQueue DCH.Unified.JoinDelete

theorem Slab.partition (a : Slab τ scan) (i : ℕ) :
    i ∈ a.sites.flatMap SiteData.ids ↔ i ∈ (side a.sites (!b)).flatMap SiteData.ids ∨
      i ∈ (stream true a.rows).flatMap SiteData.ids := by
  have eq : side a.sites (!b) = _ := a.route_order false
  rw [eq,List.flatMap_map,sites,((collect a.rows).flatMap_right SiteData.ids).mem_iff,
    List.flatMap_append,List.mem_append]
  rfl

/-- After preparation the entire owned portion is exactly the list of
stationary site footprints. Every row in the input frame is unchanged. -/
theorem EngineInput.prepared (e : EngineInput τ scan) :
    let start := routeStart e
    let dead := ((stream true e.rows).flatMap SiteData.ids).toFinset
    ∃ t ys m gone table h, (prepareRows b).Runs start t (fixedCost+4670) start.size ∧
      ReleasesAll (prepareRows b) start t (fixedCost+4670) start.size (gone ∪ dead) ∧
      Split t.heap h e.frame ∧ h.keys = (ys.flatMap SiteData.ids).toFinset ∧
      (ys.flatMap SiteData.ids).Nodup ∧ Worklist t.heap ys ∧
      Batch t.heap table 32 ((stream false e.rows).map reset) ys m gone ∧
      archiveReserve ys = archiveReserve e.toSlab.sites + surcharge m ∧
      ∃ hist, List.Forall₂ (HistoricalRow τ e.view (scan.x.family τ (!b)))
        e.w.faces.part.live.bands hist ∧ stream false hist = ys ∧
        stream true hist = (stream true e.rows).map reset ∧
        (JoinedColors e.w.faces.part.live (e.toSlab.sites.map reset) →
          OpeningHistory τ e.w.faces.part.live (hist.map Prod.snd)) := by
  intro start dead
  obtain ⟨t,ys,m,gone,table,go,aud,hp,_,away,batch,work,paid,hist⟩ := e.prepareRows_runs
  let a := e.toSlab
  have west : side a.sites (!b) = _ := a.route_order false
  have east : side a.sites b = _ := a.route_order true
  have old (i) : i ∈ e.owned ↔ i ∈ a.sites.flatMap SiteData.ids := by
    rw [←Finmap.mem_keys,e.keys,List.mem_toFinset]
  have off (i) (m : i ∈ e.frame) : i ∉ a.sites.flatMap SiteData.ids :=
    fun hit => e.split.sep i ((old i).mpr hit) m
  have sub : CertRefine.Seed.Contains e.frame t.heap := by
    intro i r lk
    rw [away i (off i (Finmap.mem_of_lookup_eq_some lk))]
    exact e.split.eq.symm ▸ Finmap.lookup_union_right
      (fun hit => e.split.sep _ hit (Finmap.mem_of_lookup_eq_some lk)) |>.trans lk
  obtain ⟨h,part,_⟩ := DisjointCoreFront.separate sub
  have before := a.side_unique (!b)
  rw [west] at before
  obtain ⟨nd,extent⟩ := batch.exact before
  refine ⟨t,ys,m,gone,table,h,go,aud,
    ⟨part.eq.trans (rows_union_comm part.sep),rows_disjoint_comm part.sep⟩,?_,nd,work,batch,?_,hist⟩
  · ext i
    have diff : i ∈ (side a.sites (!b)).flatMap SiteData.ids →
        i ∉ (stream true a.rows).flatMap SiteData.ids := by
      intro m n
      apply a.separated _ m
      rw [east,List.flatMap_map];exact n
    have separate := off i
    rw [a.partition] at separate
    have keys := Finset.ext_iff.mp hp i
    rw [part.eq,e.split.eq] at keys
    simp only [Finmap.mem_keys,Finmap.mem_union,Finset.mem_sdiff,Finset.mem_union,
      List.mem_toFinset,old,a.partition] at keys
    have dis := part.sep i
    rw [Finmap.mem_keys,List.mem_toFinset,extent,←west]
    tauto
  have cost := side_reserve a.sites
  have sum : archiveReserve (side a.sites (!b)) + archiveReserve (side a.sites b) =
      archiveReserve a.sites := by cases b;exact (Nat.add_comm ..).trans cost;exact cost
  rw [a.reverse_reserve,Nat.add_zero,west] at sum
  rw [←sum]
  rw [paid];simp only [archiveReserve,List.map_map];rfl

end DCH.Unified.Merger.TwoPhaseEngine
