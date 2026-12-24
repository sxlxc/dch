module
public import DCH.Unified.Merger.TwoPhaseEngine.OrderedOpen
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


open SideQueue Opening DCH.Unified.JoinDelete
variable {e : EngineInput τ scan} {t : Opening.Mem} {y : State}
  {hist : List (Bool × SiteData)} {m : ℕ} {gone : Finset ℕ}

theorem OpenOrder.frame (order : OpenOrder e t y hist m gone) :
    ∃ h, Split y.heap h e.frame ∧ h.keys = ((hist.map Prod.snd).flatMap SiteData.ids).toFinset ∧
      ((hist.map Prod.snd).flatMap SiteData.ids).Nodup := by
  let a := e.toSlab
  have old (i) : i ∈ e.owned ↔ i ∈ a.sites.flatMap SiteData.ids := by
    rw [←Finmap.mem_keys,e.keys,List.mem_toFinset]
  have off (i) (m : i ∈ e.frame) : i ∉ a.sites.flatMap SiteData.ids :=
    fun hit => e.split.sep i ((old i).mpr hit) m
  have sub : CertRefine.Seed.Contains e.frame y.heap := by
    intro i r lk
    rw [order.away i (off i (Finmap.mem_of_lookup_eq_some lk))]
    exact ColumnRay.included e.split.eq e.split.sep _ _ lk
  obtain ⟨h,part,_⟩ := DisjointCoreFront.separate sub
  obtain ⟨table,batch⟩ := order.opened
  have west : side a.sites (!b) = _ := a.route_order false
  have east : side a.sites b = _ := a.route_order true
  have uniq := a.side_unique (!b)
  rw [west] at uniq
  obtain ⟨nd,extent⟩ := batch.exact uniq
  have dis (i) (fw : i ∈ (side a.sites (!b)).flatMap SiteData.ids)
      (rev : i ∈ (stream true a.rows).flatMap SiteData.ids) : False := by
    apply a.separated.symm fw
    rw [east,List.flatMap_map];exact rev
  have noRev (i) (rev : i ∈ (stream true a.rows).flatMap SiteData.ids) : i ∉ gone := by
    intro bad
    obtain ⟨z,mz,_,mem⟩ := batch.freed i bad
    apply dis i _ rev
    rw [west]
    exact List.mem_flatMap.mpr ⟨z,mz,List.mem_append_right _ (Finset.mem_toList.mpr
      (Finmap.mem_keys.mpr mem))⟩
  have perm := (collect hist).flatMap_right SiteData.ids
  refine ⟨h,⟨part.eq.trans (rows_union_comm part.sep),rows_disjoint_comm part.sep⟩,?_,?_⟩
  · ext i
    have keys := Finset.ext_iff.mp order.keys i
    rw [part.eq,e.split.eq] at keys
    have separate := off i
    rw [a.partition] at separate
    simp only [Finmap.mem_keys,Finmap.mem_union,Finset.mem_sdiff,
      old,a.partition] at keys
    have un := part.sep i
    rw [Finmap.mem_keys,List.mem_toFinset,perm.mem_iff,List.flatMap_append,List.mem_append,
      extent,←west,order.reverse,List.flatMap_map]
    have keep := noRev i
    change i ∈ h ↔ (i ∈ (side a.sites (!b)).flatMap SiteData.ids ∧ i ∉ gone) ∨
      i ∈ (stream true a.rows).flatMap SiteData.ids
    tauto
  rw [perm.nodup_iff,List.flatMap_append,order.reverse,←east]
  refine List.nodup_append.mpr ⟨nd,a.side_unique b,?_⟩
  intro i hi j hj eq
  subst j
  exact a.separated.symm (west.symm ▸ ((extent i).mp hi).1) hj

theorem OpenOrder.reverse_closed (order : OpenOrder e t y hist m gone) :
    ∀ z ∈ stream true hist, z.owner = none ∧ CutList.ClosedSite scan.x y.heap z := by
  intro z mem
  obtain ⟨plain,cl⟩ := order.live _ mem
  rw [order.reverse] at mem
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mem
  have prev : CutList.ClosedSite scan.x t.heap w :=
    ⟨cl.closed,cl.length,cl.tree,cl.stored,cl.lo,cl.hi⟩
  have post := e.toSlab.move_site (h:=y.heap) (both_mem (e.toSlab.archive mw).1) prev
    (fun i off => order.order.away i (fun hit => off (e.toSlab.header_sub hit)))
  exact ⟨plain,post.closed,post.length,post.tree,post.stored,post.lo,post.hi⟩

end DCH.Unified.Merger.TwoPhaseEngine
