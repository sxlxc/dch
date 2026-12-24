module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.West
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Prepass
import Mathlib.Tactic

/-! Initialize the representative prepass from raw equality rows and retain a straddling pair of cursors for later splits. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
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
open Index (equality_interval projected)
variable {raw : List (SiteBand S T H)} {ys : List SiteData} {b : Bool} {size : ℕ}

variable {v : State}
open MergerCharges SplitterFast

variable {o u frame g : Heap} {loc : Point → Loc}
  {js : List (Refine.Job T S D)} {edit : List SiteData}

def Ranged (x : Data) (sd : Bool) (τ : Params) (v : State) (js : List (Refine.Job T S D)) :=
  ∀ j ∈ js, Straddles x sd τ v.heap j

def Started (x : Data) (b : Bool) (τ : Params) (v : State) (j : Refine.Job T S D) :=
  ∃ a ∈ x.lane (!b), ∃ d ∈ x.lane (!b),
    field v.heap j.z.addr 7 = .ptr a.addr ∧ field v.heap j.z.addr 8 = .ptr d.addr ∧
    Index.Tight (Ribbon.reps x (!b) τ) ∅ (a.eval τ) j.a.point.1 ∧ j.d.point.1 ≤ (d.eval τ).1

theorem Started.straddles {j : Refine.Job T S D} (p : Started x b τ v j) :
    Straddles x b τ v.heap j := by
  obtain ⟨a,ma,d,md,l,r,west,le⟩ := p
  exact ⟨a,ma,d,md,l,r,west.2.1,le⟩

theorem started (built : Loaded x b τ base zs blocks v ys)
    (surf : Ribbon.Surface x (!b) f τ S D)
    (gp : GeneralPosition (T ∪ S : Finset Point)) (dis : Disjoint T S) :
    ∀ j ∈ jobs blocks ys, Started x b τ v j := by
  obtain ⟨_,_,stack,found⟩ := built.retained
  intro j m
  have mem := List.mem_map_of_mem (f:=Refine.Job.z) m
  rw [(jobs_sites built.models).1] at mem
  obtain ⟨block,mb,z,rfl,model⟩ := from_jobs built.models m
  have mz : z ∈ ys := List.mem_reverse.mp mem
  obtain ⟨_,exits,_⟩ := found z mz
  obtain ⟨w,head⟩ := (stack.brackets z mz).1
  obtain ⟨_,_,l,lo,adj,hit⟩ := model.1
  obtain ⟨_,_,r,hi,adj',hit'⟩ := model.2.1
  obtain ⟨ll,lr⟩ := Range.strictly_inside (e:=block.a) gp dis adj hit
  obtain ⟨_,rr⟩ := Range.strictly_inside (e:=block.b) gp dis adj' hit'
  refine ⟨_,exits.1 l lo,_,exits.2 r hi,?_,?_,⟨(surf.in_reps (exits.1 l lo)).mpr (west_open (e:=block.a) surf (exits.1 l lo) adj hit),ll.le,?_⟩,rr.le⟩
  · change field v.heap z.addr 7 = _
    change z.lo.line = some l at lo
    simp [field,head,siteRow,bracketL,lo,optPtr]
  · change field v.heap z.addr 8 = _
    change z.hi.line = some r at hi
    simp [field,head,siteRow,bracketR,hi,optPtr]
  intro q mq lt
  have mq' : q ∈ ClippedChain (Ribbon.reps x (!b) τ) ∅ := by
    simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp mq
  rw [surf.chain] at mq'
  obtain ⟨v,mv,_,rfl⟩ := Ribbon.mem_reps.mp mq'
  exact lr.trans_le (adj.2.2.2 _ (surf.vertex mv) lt)

theorem sites_ready (built : Loaded x b τ base zs blocks s ys)
    (part : Split s.heap o frame) (keys : o.keys = (footprint (jobs blocks ys) []).toFinset)
    (lane : LaneAccess x b f τ T) (surf : Ribbon.Surface x (!b) f τ S D)
    (width : ∀ block ∈ blocks, block.a.point.1 < block.b.point.1)
    (inv : ∀ v ∈ x.lane (!b), loc (v.eval τ) = v)
    (pos : Positive (discretize S D) (jobs blocks ys))
    (cur : ∀ j ∈ jobs blocks ys, Started x b τ s j) :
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
    exact surf.inner ((discretize_innerSpan (T:=S) (H:=D) _).mp (roof.outerSpan _ (inside _ mw)))
  · exact equality_interval (u:=z.lo.vertex) (v:=z.hi.vertex)
      (e:=block.a) (f:=block.b) lane.pin lane.chain model.1.2.1 model.2.1.2.1
      (by simpa using lo) (by simpa using hi) (width _ mb).le sub.subset model.2.2.1
  obtain ⟨a,ma,_,_,ptr,_,start,_⟩ := cur _ m
  obtain ⟨_,_,eq⟩ := List.append_of_mem ma
  obtain ⟨row,rd,_,ca,_⟩ := surf.lane.pin.links _ a _ eq
  refine ⟨a.eval τ,row,?_,by rw [inv _ ma];exact rd,by rw [inv _ ma];exact ca,start⟩
  rw [inv _ ma,field,projected part keys m _ (by simp [SiteData.ids])]
  exact ptr

open Index (sites count restore)

theorem Prepared.layoutAt (p : Prepared x b τ f frame o s t js g u)
    (layout : Refine.Layout frame s js []) (keys : o.keys = (footprint js []).toFinset)
    (list : Worklist o (sites js)) :
    Refine.Layout u t js [] := by
  obtain ⟨_,nd,_,_,head,zero,blank,_⟩ := layout
  refine ⟨⟨o,p.layout,keys⟩,nd,by simp,?_,p.keep.1.trans head,
    (p.keep.2 _ (by decide)).trans zero,(p.keep.2 _ (by decide)).trans blank,by simp [StackRows]⟩
  exact Fusion.Worklist_mono list (fun _ _ rd => p.layout.read rd)

theorem Prepared.restore (p : Prepared x b τ f frame o s t js g u)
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


theorem ready_move (p : Prepared x b τ f frame o s t js g u)
    (part : Split s.heap o frame) (keys : o.keys = (footprint js []).toFinset)
    (cur : Ranged x b τ s js) (res : Siblings x b g s js) :
    Ranged x b τ t js ∧ Siblings x b g t js := by
  have same (j) (m : j ∈ js) (i) (mi : i ∈ j.z.ids) : t.heap.lookup i = s.heap.lookup i :=
    (projected p.layout keys m _ mi).symm.trans (projected part keys m _ mi)
  refine ⟨?_,fun j m => (res _ m).move (same j m)
    ⟨p.keep.2 _ (by decide),p.keep.2 _ (by decide)⟩⟩
  intro j m
  unfold Straddles field
  rw [same j m _ (by simp [SiteData.ids])]
  exact cur j m


end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
