module
public import DCH.Unified.Merger.DisjointCoreWindow.SideExterior
public import DCH.Unified.Merger.DisjointCoreWindow.Reassigned
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open CutList Scrubbing WindowQueue Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}

structure CenterSides (r : ℕ) (I J : Inputs) (K G : Finset Point) (u u' : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (f : Heap)
    (x : Data) (a : Anchors) (lo hi : Loc) (zs : List SiteData) (s t : Store R_win 10) : Prop where
  center : CenterOutput r I J G u u' b flip p xs f x a lo hi zs s
  lanes : TaggedLanes t.heap J G
  names : LaneNames I J G b flip p xs u u' x a lo hi t.heap
  hull : t.reg (win 20) = a.preHull ∧ t.reg (win 21) = a.postHull
  order : zs.Perm (queueSites x s)
  reserve : archiveReserve (exterior s (x.archive false)) +
    archiveReserve (exterior s (x.archive true)) +
    archiveReserve (side zs false) + archiveReserve (side zs true) = x.reserve
  keys : t.heap.keys = s.heap.keys
  activateSide : ∀ d, ∃ w, (activate d).Runs t w 33 t.size ∧ w.heap = t.heap ∧ Active t w zs d
  result : ∃ g g' saved gone, Split s.heap g (saved ∪ f) ∧ Split t.heap g' (saved ∪ f) ∧
    saved.Disjoint f ∧ Partitioned s t g g' zs blank ∧ Rewired g g' zs ∧
    Chains g' (exteriorIds s x) ∧ Indices x b flip a r gone {s with heap := t.heap} g' ∧
    (∀ c ∈ gone, c.addr ∉ t.heap) ∧
    (∃ es τ A B, SavedTape saved (t.reg (win 19)) es ∧ TieBookWrapper.Padded A B ∧
      Certificate τ B x ∧ ∀ view : SpliceView, view.old = a.pivot.eval τ →
      view.leftEnd = some (lo.eval τ) → view.rightEnd = some (hi.eval τ) →
      ∀ e ∈ savedEntries x lo a.pivot hi τ B view, e ∈ (es.map cells).map projected) ∧
    ∃ y : Data, (∀ d, (y.lane d).map Loc.point = source J G d) ∧
      (∀ d, y.archive d = exterior s (x.archive d)) ∧ OrientedHits y ∧
      (∀ d, Deck g' r d (y.cuts d)) ∧
      ∀ᶠ τ in levels, ∀ d, Geometry τ (painted τ I K) (painted τ J G) x y d ∧
        (y.lane d).map (Loc.eval τ) = (painted τ J G).side d ∧ CurrentOwners τ y d

theorem partitionCenter_runs
    (out : CenterOutput r I J G u u' b flip p xs f x a lo hi zs s)
    (orig : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ t, routine.Runs s t 1960 s.size ∧
      CenterSides r I J K G u u' b flip p xs f x a lo hi zs s t := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := orig.state
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨w,_,saved,g,gone,prior,_,frame,part,dis,rows,paths,clip,idx,off,_,_,eq⟩ := out.result
  have perm : zs.Perm (queueSites x s) := by
    simpa only [queueSites,extracted,keep_selected (v:=w) (s:=s) (fun i _ => clip.regs i)]
      using prior.order
  obtain ⟨t,g',run,sp,post⟩ := routine_runs part (blank_iff.mpr rows) out.unique out.small out.head
  have log := post.rewired rows
  have ks : t.heap.keys = s.heap.keys := by
    simp only [part.eq,sp.eq,Finmap.keys_union,post.keys_eq]
  have mem (i) : i ∈ t.heap ↔ i ∈ s.heap := by rw [← Finmap.mem_keys,ks,Finmap.mem_keys]
  obtain ⟨l,r',vs,old,pts,locs,src,names,low⟩ := out.names.edit
  obtain ⟨es,τ,A,B,tape,pad,cert,cov⟩ := frame.tape
  let marked := vs.map (assigned x lo a.pivot hi)
  let y := exteriorData x s b ((l ++ [lo]) ++ marked ++ hi :: r') gone
  have shape : x.lane b = (l ++ [lo]) ++ a.pivot :: hi :: r' := by simp [old]
  have now := assigned_source orig edit shape pts gone s
  refine ⟨t,run,out,log.lanes part sp out.lanes,⟨fun q m ne =>
    (out.names.survivor q m ne).imp_right (mem _).mpr,out.names.lowered,out.names.other,
    l,r',vs,old,pts,fun z m => (mem _).mpr (locs z m),src,names,low⟩,
    ⟨post.hull.1.trans out.hull.1,post.hull.2.trans out.hull.2⟩,perm,?_,ks,
    activate_runs post.heads,g,g',saved,gone,part,sp,dis,post,log,log.archives perm paths,
    log.indices perm live.graph idx part sp,fun c mc hit => clip.released c mc ((mem _).mp hit),
    ⟨es,τ,A,B,by rw [post.saved,clip.regs];exact tape,pad,cert,
      fun view a b c => (cov view a b c).1⟩,
    y,?_,fun _ => rfl,exterior_oriented out.oriented out.facing off marked shape,
    log.decks perm live.graph idx,?_⟩
  · rw [Nat.add_assoc,side_reserve];exact out.reserve
  · intro d
    by_cases e : d = b
    · simpa only [y,exteriorData,e,ite_true,List.map_append,marked,assigned_points] using src
    have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    simpa [y,exteriorData,ne] using out.names.other
  filter_upwards [eq,prep.logic.cert,edit.geometry,now] with τ exact_ cert step owned
  exact fun d => ⟨geometry step.1 (cert.directions d) exact_ _ _,owned d⟩

def centerSidesRoutine (flip : Bool) : Routine R_win 10 :=
  .seq (win 8) (queuedCenterRoutine flip) routine

theorem centerSidesRoutine_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t v u' x a lo hi zs, (centerSidesRoutine flip).Runs s t
      ((C_center + 1961) * (1+xs.length))
      (C_core * volume I + C_queue_space * (1+xs.length) + f.keys.card) ∧
      CenterSides r I J K G u u' b flip p xs f x a lo hi zs v t := by
  obtain ⟨_,_,_,_,_,_,_,first,out,_,_,orig,_⟩ := queuedCenterRoutine_trace rep fixed edit part cur root input
  obtain ⟨t,last,res⟩ := partitionCenter_runs out orig edit
  exact ⟨t,_,_,_,_,_,_,_,(Routine.seq_runs (win 8) first last).mono
    (by rw [Nat.add_mul];omega) (max_le le_rfl first.output_size),res⟩

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
