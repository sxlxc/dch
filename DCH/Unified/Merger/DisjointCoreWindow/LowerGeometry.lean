module
public import DCH.Unified.Merger.DisjointCoreWindow.LowerClip
public import DCH.Unified.Merger.DisjointCoreWindow.ReplacementSides
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

open SideQueue
variable {zs : List SiteData} {data : Data}

theorem lowered_shape (graph : Graph x r h) {l r' : List Loc}
    (shape : x.lane b = (l ++ [lo]) ++ a.pivot :: hi :: r') (d : Bool) :
    (exteriorData x s b ((l ++ [lo]) ++ [lowerLoc a.pivot].map (assigned x lo a.pivot hi)
      ++ hi :: r') ∅).lane d = (x.lane d).map (loweredLoc x a lo hi) := by
  have same {vs : List Loc} (off : a.pivot ∉ vs) : vs.map (loweredLoc x a lo hi) = vs := by
    refine (List.map_congr_left (g:=id) (fun w m => ?_)).trans (List.map_id _)
    simp [loweredLoc,show w ≠ a.pivot from fun e => off (e ▸ m)]
  simp only [exteriorData]
  split
  next e =>
    subst d
    have nd := lane_nodup graph b
    rw [shape] at nd ⊢
    have left : a.pivot ∉ l ++ [lo] := fun m =>
      (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
    have right := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    rw [List.map_append (l₁:=l ++ [lo]),same left,List.map_cons,List.map_cons,same right]
    simp [loweredLoc]
  next ne =>
    exact (same fun m => ne ((lane_side graph m).symm.trans
      (lane_side graph (b:=b) (by simp [shape] : a.pivot ∈ x.lane b)))).symm

structure DemotedLanes (x data : Data) (r : ℕ) (b : Bool) (a : Anchors)
    (I J : Inputs) (K G : Finset Point) (t : Store R_win 10) (g : Heap) : Prop where
  indices : Indices x b true a r ∅ t g
  caches : ∀ q ∈ x.all, g.lookup q.cache = some (cached (demoted a.pivot q))
  cuts_eq : ∀ d, data.cuts d = (retainedCuts x b ∅ d).map (scrubCut t)
  cuts : ∀ d, Deck g r d (data.cuts d)
  archives : ∀ d, data.archive d = exterior t (x.archive d)
  oriented : OrientedHits data
  protectedPaths : ∀ d, (data.lane d).map Loc.point = source J G d ∧
    (∃ j, Tagged t.heap (data.lane d) j) ∧ ∀ q ∈ data.lane d, Live t.heap q ∧ Safe x t.heap q
  exact : ∀ᶠ τ in levels, ∀ d, Geometry τ (painted τ I K) (painted τ J G) x data d ∧
    (data.lane d).map (Loc.eval τ) = (painted τ J G).side d ∧ CurrentOwners τ data d

theorem DemotedLanes.paths (a₀ : DemotedLanes x data r b a I J K G t g) (d : Bool) :
    (data.lane d).map Loc.point = source J G d ∧
    (∃ j, Tagged t.heap (data.lane d) j) ∧ ∀ q ∈ data.lane d, Live t.heap q :=
  let m := a₀.protectedPaths d
  ⟨m.1,m.2.1,fun q h => (m.2.2 q h).1⟩

theorem lower_data
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (model : CleanSplice D r I K u cost b p xs J G true pkt h f x a lo hi y)
    (edit : PerturbedEdit I K b p xs J G true) (chords : Chords x b)
    (post : Lowered x a lo hi (scrubIncident v (tab a.pivot)) s t w core)
    (sp : Split t.heap core (saved ∪ f)) (part : Split z.heap g (saved ∪ f))
    (route : Routed x t z core g zs)
    (empty : ∀ᶠ τ in levels, expired x τ b ((painted τ J G).side b).toFinset = ∅) :
    ∃ data, DemotedLanes x data r b a I J K G {t with heap := z.heap} g := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,_,_,_,_,_,_,_,pad,cert,_⟩ := st.history
  have idx := route.log.indices route.order live.graph (lower_indices st post sp) sp part
  obtain ⟨l,r',span,cur⟩ := model.plan.current
  have shape : x.lane b = (l ++ [lo]) ++ a.pivot :: hi :: r' := by simp [span]
  let vs := [lowerLoc a.pivot].map (assigned x lo a.pivot hi)
  let data := exteriorData x t b ((l ++ [lo]) ++ vs ++ hi :: r') ∅
  have orient := orientedHits prep.logic
  have sel (i) := (lower_selection st post i).trans (st.stage.selection i)
  have clear : FacingClear x b a.pivot t := by
    intro q mq e me kind l ml i mi j mj
    obtain ⟨m,off⟩ := List.mem_filter.mp mq
    have miss : ¬ selected t q.addr := of_decide_eq_true off
    exact not_or.mp (fun touch => miss ((port_selection _).mp
      (affected_oriented orient live.graph pad cert chords prep.near sel m me kind ml mi mj touch)))
  refine ⟨data,idx,?_,fun _ => rfl,idx.decks,fun _ => rfl,
    exterior_oriented orient clear (by simp [NoExterior]) vs shape,?_,?_⟩
  · intro q m
    obtain ⟨d,md⟩ : ∃ d, q ∈ x.lane d :=
      (List.mem_append.mp m).elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
    refine (route.log.away _ ?_).trans (((lower_lane st post d).2 q md).2)
    intro hit
    obtain ⟨u,mu,e⟩ := List.mem_map.mp ((headers route.order _).mp hit).1
    exact (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2 _
      (List.mem_append_left _ (cache_key m)) _ (List.mem_flatMap.mpr ⟨u,mu,by rw [← e];simp [SiteData.ids]⟩) rfl
  · intro d
    have pts : (data.lane d).map Loc.point = source J G d := by
      by_cases e : d = b
      · subst d;simp only [data,exteriorData,ite_true];exact cur vs (assigned_points.trans (model.plan.lower rfl))
      have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
      simpa [data,exteriorData,ne] using model.plan.other
    refine ⟨pts,?_⟩
    rw [show data.lane d = _ from lowered_shape (s:=t) live.graph shape d]
    obtain ⟨⟨j,path⟩,rows⟩ := lower_lane_safe st post d
    refine ⟨⟨j,path.toLayout,fun i lt => route.log.preserve sp part (sp.read (path.nodeRow i lt))
      (.inl (by simp [TaggedBridgeSearch.taggedRow]))⟩,?_⟩
    intro q m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    obtain ⟨liveRow,safe⟩ := (rows u mu).1
    obtain ⟨⟨c,cache,ptr⟩,rec_,⟨w,loc,inc,cut⟩,lk⟩ := Live.embed sp liveRow
    have kept := route.log.preserve sp part loc (.inr (by simp [inc]))
    obtain ⟨_,⟨_,⟨_,orig,_⟩,_⟩⟩ := liveRow
    refine ⟨?_,safe.move orig (kept.trans (loc.symm.trans (sp.read orig)))⟩
    refine ⟨⟨c,route.log.preserve sp part cache (.inr (by simp [ptr])),ptr⟩,rec_,
      ⟨w,kept,inc,cut⟩,route.log.preserve sp part lk (.inr ?_)⟩
    intro n
    change optPtr (rec_.hitSites 0) ≠ .scalar n
    cases rec_.hitSites 0 <;> simp [optPtr]
  have now := assigned_source (vs:=[lowerLoc a.pivot]) model edit shape (model.plan.lower rfl) ∅ t
  filter_upwards [empty,prep.logic.cert,edit.geometry,now] with τ nil prior step owned
  exact fun d => ⟨geometry step.1 (prior.directions d) nil.symm _ _,owned d⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
