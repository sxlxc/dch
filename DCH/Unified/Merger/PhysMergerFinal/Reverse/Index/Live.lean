module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Initial
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Prepass
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Loop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open FingerTree24Mut (Step)
open Second.Direction (Keeps bit)
variable {S T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {blocks old : List (HeldSegment S D tab)} {x : Data} {side : Bool} {τ : Params}
    {d f h base : Heap} {s t : State} {bs : List (SiteBand S T H)}
    {w : Word} {zs prior : List SiteData} {pins : List ℕ}


open Second Refine Historical
variable {raw : List (SiteBand S T H)} {ys : List SiteData} {b : Bool} {size : ℕ}

variable {v : State}
open MergerCharges SplitterFast

variable {o u frame g : Heap} {loc : Point → Loc}
  {js : List (Refine.Job T S D)} {edit : List SiteData}

theorem projected {h : Heap} (part : Split h o frame) (keys : o.keys = (footprint js []).toFinset)
    {j : Refine.Job T S D} (m : j ∈ js) :
    ∀ i ∈ j.z.ids, o.lookup i = h.lookup i := by
  intro i mi
  have hit : i ∈ o := Finmap.mem_keys.mp (by
    rw [keys,footprint,List.append_nil]
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem m,mi⟩))
  rw [part.eq,Finmap.lookup_union_left hit]

theorem projectedList (layout : Refine.Layout frame s js [])
    (part : Split s.heap o frame) (keys : o.keys = (footprint js []).toFinset) :
    Worklist o (sites js) := by
  apply Phase.worklist_move layout.2.2.2.1
  intro i mi row lk
  obtain ⟨_,m,hit⟩ := List.mem_flatMap.mp mi
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
  exact (projected part keys mj i hit).trans lk

theorem sites_ready (built : Loaded x b τ base zs blocks s ys)
    (part : Split s.heap o frame) (keys : o.keys = (footprint (jobs blocks ys) []).toFinset)
    (lane : LaneAccess x b f τ T) (outer : LaneAccess x (!b) f τ S)
    (width : ∀ block ∈ blocks, block.a.point.1 < block.b.point.1)
    (inv : ∀ v ∈ x.lane (!b), loc (v.eval τ) = v)
    (pos : Positive (discretize S D) (jobs blocks ys))
    (cur : Bracketed x b τ s (jobs blocks ys)) :
    ∀ j ∈ jobs blocks ys, Site x b τ f o loc j := by
  intro j m
  have mem := List.mem_map_of_mem (f:=Refine.Job.z) m
  rw [(jobs_sites built.models).1] at mem
  obtain ⟨block,mb,z,rfl,model⟩ := from_jobs built.models m
  have sub := (built.pending lane.chain.order width _ m).lane
  have roof := (pos _ m).1
  obtain ⟨lo,hi⟩ := built.ends z (List.mem_reverse.mp mem)
  have inside (w) (mw : w ∈ z.inner) :
      (w.eval τ).1 ∈ Set.Icc block.a.point.1 block.b.point.1 := by
    have h := List.mem_map_of_mem (f:=Loc.eval τ) mw
    rw [model.2.2.1] at h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have ord := upperChain_increasing T
  rw [←lane.chain.order,List.pairwise_map] at ord
  refine ⟨sub,ord.sublist sub,inside,?_,?_,?_⟩
  · intro w mw
    exact (discretize_innerSpan (T:=S) (H:=D) _).mp (roof.outerSpan _ (inside _ mw))
  · exact equality_interval (u:=z.lo.vertex) (v:=z.hi.vertex)
      (e:=block.a) (f:=block.b) lane.pin lane.chain model.1.2.1 model.2.1.2.1
      (by simpa using lo) (by simpa using hi) (width _ mb).le sub.subset model.2.2.1
  obtain ⟨a,ma,_,_,west,_,hit,_,lt,_,tight⟩ := cur _ m
  obtain ⟨pre,post,eq⟩ := List.append_of_mem ma
  obtain ⟨r,row,_,ca,_⟩ := outer.pin.links _ _ _ eq
  refine ⟨a.eval τ,r,?_,?_,?_,hit,lt.le,tight⟩
  · rw [inv _ ma,field,projected part keys m _ (by simp [SiteData.ids])]
    exact west
  · rwa [inv _ ma]
  rwa [inv _ ma]

theorem Ready.layoutAt (p : Ready x b τ f frame o s t js g u)
    (layout : Refine.Layout frame s js []) (keys : o.keys = (footprint js []).toFinset)
    (list : Worklist o (sites js)) :
    Refine.Layout u t js [] := by
  obtain ⟨_,nd,_,_,head,zero,blank,_⟩ := layout
  refine ⟨⟨o,p.layout,keys⟩,nd,by simp,?_,p.keep.1.trans head,
    (p.keep.2 _ (by decide)).trans zero,(p.keep.2 _ (by decide)).trans blank,by simp [StackRows]⟩
  exact Fusion.Worklist_mono list (fun _ _ rd => p.layout.read rd)

theorem Ready.move (p : Ready x b τ f frame o s t js g u)
    (part : Split s.heap o frame) (keys : o.keys = (footprint js []).toFinset)
    (cur : Bracketed x b τ s js) (res : Siblings x b g s js) :
    Bracketed x b τ t js ∧ Siblings x b g t js := by
  have same (j) (m : j ∈ js) (i) (mi : i ∈ j.z.ids) : t.heap.lookup i = s.heap.lookup i :=
    (projected p.layout keys m _ mi).symm.trans (projected part keys m _ mi)
  refine ⟨?_,fun j m => (res _ m).move (same j m)
    ⟨p.keep.2 _ (by decide),p.keep.2 _ (by decide)⟩⟩
  intro j m
  unfold Cursors field
  rw [same j m _ (by simp [SiteData.ids])]
  exact cur j m

theorem Ready.restore (p : Ready x b τ f frame o s t js g u)
    (feed : ClosedFeed u v edit) (fixed : Refine.Fixed t v) :
    ∃ y, restore.Runs v y (17 * count js + 1) v.size ∧ ClosedFeed frame y edit ∧
      (∀ i : Fin R_core, 10 ≤ i.val → i ≠ cell 30 → saved y i = saved s i) := by
  obtain ⟨out,part,keys,clean⟩ := feed.rows
  obtain ⟨y,go,after,keep⟩ := p.undo.restore_runs part (fixed _ (by decide)) feed.empty
  refine ⟨y,go,⟨keep.1.trans feed.cursor,(keep.2 _ (by decide)).trans feed.empty,
    (keep.2 _ (by decide)).trans feed.head,?_,feed.distinct,out,after,keys,clean⟩,
    fun i hi d => (keep.2 i d).trans ((fixed _ hi).trans (p.keep.2 _ d))⟩
  apply feed.stack.move
  intro i mi
  have m : i ∈ out := Finmap.mem_keys.mp (by rw [keys];exact List.mem_toFinset.mpr mi)
  rw [part.eq,after.eq,Finmap.lookup_union_left m,Finmap.lookup_union_left m]

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
