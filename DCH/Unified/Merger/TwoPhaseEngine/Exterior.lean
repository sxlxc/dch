module
public import DCH.Unified.Merger.TwoPhaseEngine.Arrange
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
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open ArchivePath CutList RetireQueue DCH.Unified.JoinDelete
variable {a : Slab τ (ofScan scan)} {k h : Heap}

theorem Slab.ext_disjoint (a : Slab τ (ofScan scan)) {z : SiteData} {d : Bool} (m : z ∈ a.ext d) :
    z.ids.Disjoint a.footprint := by
  obtain ⟨_,graph,_⟩ := a.closed
  have nd := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.1
  have mz := ext_source scan.scan.edit.edit.routed.archives m
  have off : z.addr ∉ a.ids := of_decide_eq_true (List.mem_filter.mp m).2
  intro i hi hit
  obtain ⟨y,my,hy⟩ := List.mem_flatMap.mp hit
  have n := (a.original my).1
  obtain ⟨j,lj,ej⟩ := List.mem_iff_getElem.mp mz
  obtain ⟨l,ll,el⟩ := List.mem_iff_getElem.mp n
  have pw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp nd).2
  rcases lt_trichotomy j l with lt|eq|lt
  · have dis := pw j l lj ll lt
    rw [ej,el] at dis
    exact dis hi hy
  · subst l
    obtain rfl := ej.symm.trans el
    exact off (List.mem_map_of_mem my)
  have dis := pw l j ll lj lt
  rw [ej,el] at dis
  exact dis hy hi

structure Exterior (a : Slab τ (ofScan scan)) (frame : Heap) : Prop where
  caller : ∃ core dir es, Split frame core (dir ∪ f) ∧ dir.Disjoint f ∧
    SavedTape dir (scan.s.reg (Handoff.cell 33)) es
  lanes : ∀ d, (scan.data.lane d).map Loc.point = source J G d ∧
    (∃ j, TaggedLane.Tagged frame (scan.data.lane d) j) ∧
    ∀ q ∈ scan.data.lane d, TaggedLane.Live frame q
  paths : Chains frame a.remaining
  spine : SpineCore.Extract.line frame a.exteriorSpine
  sites : ∀ d, ∀ z ∈ a.ext d, ClosedSite scan.x frame z
  cuts : ∀ d, Deck frame r d (scan.data.cuts d)

theorem Layout.exterior_frame (L : Layout a k)
    (fixed : ∀ i ∉ a.footprint, h.lookup i = k.lookup i) : Exterior a h := by
  have move {j is} (w : Walk k j is) (sub : is ⊆ both a.remaining) : Walk h j is :=
    w.move fun _ m _ lk => ⟨_,(fixed _ (a.disjoint_headers (sub m))).trans lk,rfl⟩
  have unchanged (i) (m : i ∉ siteRows scan.x) : h.lookup i = k.lookup i :=
    fixed _ fun n => m (a.subRows n)
  refine ⟨?_,spliced_lanes scan (fun i m => (unchanged i m).trans
    (L.away i fun n => m (header_row n))),⟨fun d => ⟨move (L.paths.path d).1 ?_,
    move (L.paths.path d).2 ?_⟩,L.paths.unique⟩,⟨move L.line.1 a.spine_sub,
      move L.line.2 (fun _ m => a.spine_sub (List.mem_reverse.mp m))⟩,?_,?_⟩
  · obtain ⟨core,dir,es,sp,sep,tape,inside⟩ := L.tape
    have sub : CertRefine.Seed.Contains (dir ∪ f) h := by
      intro i row lk
      have off := fun m => sp.sep i m (Finmap.mem_of_lookup_eq_some lk)
      rw [fixed i (fun n => off (inside i n)),sp.eq,Finmap.lookup_union_right off,lk]
    obtain ⟨g,part,_⟩ := DisjointCoreFront.separate sub
    exact ⟨g,dir,es,⟨part.eq.trans (rows_union_comm part.sep),rows_disjoint_comm part.sep⟩,sep,tape⟩
  · exact fun _ n => member_iff.mpr ⟨d,n⟩
  · exact fun _ n => member_iff.mpr ⟨d,List.mem_reverse.mp n⟩
  · exact fun d z m => move_closed (L.exterior d z m) fun i n => fixed _ (a.ext_disjoint m n)
  intro d
  obtain ⟨_,graph,_⟩ := a.closed
  obtain ⟨_,rd,head⟩ := (L.decks d).header
  refine (L.decks d).move (fun i m => unchanged i ?_) ⟨_,(unchanged _ ?_).trans rd,head⟩
  · intro hit
    exact (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.2 _
      (List.mem_append_right _ (cut_subset scan.scan.edit.edit.edit d m)) _ (in_sites hit) rfl
  exact fun hit => (List.nodup_cons.mp graph.unique).1 (List.mem_append_right _ (in_sites hit))

end DCH.Unified.Merger.TwoPhaseEngine
