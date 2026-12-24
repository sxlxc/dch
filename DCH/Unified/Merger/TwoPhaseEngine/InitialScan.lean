module
public import DCH.Unified.Merger.TwoPhaseEngine.ReachablePadding
import all DCH.Unified.Merger.DisjointCoreWindow.EditRetire
import all DCH.Unified.Merger.DisjointCoreWindow.GuardedEdit
import all DCH.Unified.Merger.PhysMergerStep.Reachable
import Mathlib.Tactic

/-! Track the two initial chord families along a replacement. The public
scan interface retains only the facts needed for a generic historical edit.
The singleton example needs the extra fact that the unchanged side is still
the same side of the newly initialized graph. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DCH.JoinDelete.Physical (Directory)
variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f : Heap} {s : Store R_win 10}

namespace CutList
open ArchivePath SymbolicApply Scrubbing TaggedLane Filter SideQueue

private theorem initial_replacementClip_runs (rep : CoreRep D r I K u cost h) (fixed : ∀ d, ChordInput r h d)
    (edit : PerturbedEdit I K b p xs J G false) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) false xs) :
    ∃ z x data a lo hi, replacementClip.Runs s z
      (57093 + xs.length * (208 + 3 * predClock polyOrient))
      (C_core * volume I + f.keys.card + 13 + 4*xs.length) ∧
      (∀ d, Chords x d) ∧ (∃ u', LaneNames I J G b false p xs u u' x a lo hi z.heap) ∧
      ReplacementOutput r I J K G b xs f x data a lo hi z := by
  obtain ⟨y,s',x,a,lo,hi,first,marked,owners,v,w,saved,tab,st,_⟩ :=
    prepareMarked_runs rep edit part cur root input
  obtain ⟨_,_,model⟩ := cleanLane_runs st edit input
  have chords := model.input_chords (fixed b)
  have both : ∀ d, Chords x d := by
    obtain ⟨before,tab,old,live,lane,cuts⟩ := st.stage.origin
    intro d
    simpa only [Chords,← lane,← cuts] using fixed d before old tab live
  obtain ⟨t,second,post⟩ := dropAndLink_runs st marked model edit
  obtain ⟨core,sp,frame⟩ := marked_frame st post
  obtain ⟨z,g,gone,last,split,clip,empty,eq⟩ := releaseMarked_runs st post sp frame model edit chords
  obtain ⟨data,lanes⟩ := marked_lanes st post sp frame split clip empty eq model edit chords
  obtain ⟨_,_,_,_,_,_,_,live,_,_,_,_,τ,A,B,pad,cert,snap⟩ := st.history
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  have run := Routine.seq_runs (win 8) first (Routine.seq_runs (win 8) second last)
  have safe := safe_removal model edit chords eq
  have same := keep_selected (v:=t) (s:=z) (fun i _ => clip.regs i)
  have ids : exteriorIds z x = exteriorIds t x := by
    funext d;simp [exteriorIds,exterior,same]
  refine ⟨z,x,data,a,lo,hi,run.mono (by omega)
    (max_le le_rfl (max_le first.output_size (second.output_size.trans first.output_size))),
    both,marked_names st post sp split clip empty model,⟨_,live.graph⟩,⟨_,prep.logic⟩,
    splice_geometry model edit,prep.near,
    ⟨(clip.regs 20).trans post.hull.1,(clip.regs 21).trans post.hull.2⟩,
    fun i => (same i).trans ((selection_after st post i).trans (st.stage.selection i)),
    owners,t,core,saved,g,gone,split,st.apart,post.dis,sp,clip,lanes,
    by rw [ids];exact clip.archives live.graph frame.chains,
    marked_queue st post sp clip,marked_contents st post sp clip,
    ⟨τ,A,B,pad,cert,by rw [clip.regs,post.saved];exact snap⟩,safe.1,empty,safe.2.2,eq⟩

private theorem initial_replacementSides_runs (rep : CoreRep D r I K u cost h) (fixed : ∀ d, ChordInput r h d)
    (edit : PerturbedEdit I K b p xs J G false) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) false xs) :
    ∃ t v x data a lo hi zs u', replacementSides.Runs s t
      (60305 + xs.length * (208 + 3 * predClock polyOrient))
      (C_core * volume I + f.keys.card + 13 + 4*xs.length) ∧
      (∀ d, Chords x d) ∧ ReplacementSides r I J K G b p xs u u' f x data a lo hi zs v t := by
  obtain ⟨v,x,data,a,lo,hi,first,both,⟨u',names⟩,out⟩ := initial_replacementClip_runs rep fixed edit part cur root input
  obtain ⟨_,_,saved,core,gone,sp,dis,apart,_,clip,lanes,paths,queue,⟨_,graph,contents⟩,
    ⟨τ,A,B,pad,cert,snap⟩,_,_,_,exact_⟩ := out.result
  obtain ⟨es,tape,covers⟩ := snap.covers graph pad cert out.near
  obtain ⟨t,g,zs,last,after,routed⟩ := queueSides_runs queue sp graph
  have moved := contents.rewire graph routed.log routed.order
  have ext (d) (q) (m : q ∈ data.archive d) : ClosedSite x g q := by
    rw [lanes.archives] at m
    have sub := (List.mem_filter.mp m).1
    apply moved.closed graph
    cases d <;> simp [Data.both,sub]
  have keys : t.heap.keys = v.heap.keys := by
    simp only [after.eq,sp.eq,Finmap.keys_union,routed.log.keys]
  have mem (i) : i ∈ t.heap ↔ i ∈ v.heap := by rw [← Finmap.mem_keys,keys,Finmap.mem_keys]
  obtain ⟨l,r',vs,old,pts,locs,src,fresh,low⟩ := names.edit
  exact ⟨t,v,x,data,a,lo,hi,zs,u',(Routine.seq_runs (win 8) first last).mono
    (by omega) (max_le le_rfl first.output_size),both,out,⟨fun q m ne =>
    (names.survivor q m ne).imp_right (mem _).mpr,names.lowered,names.other,
    l,r',vs,old,pts,fun q m => (mem _).mpr (locs q m),src,fresh,low⟩,
    ⟨routed.hull.1.trans out.hull.1,routed.hull.2.trans out.hull.2⟩,
    activate_runs routed.heads,core,g,saved,gone,after,apart,dis,routed,
    marked_rewired routed.log routed.order graph sp after lanes,
    fun _ _ m => moved.queued graph routed.order m,ext,
    routed.log.archives routed.order paths,fun c mc m => clip.released c mc ((mem _).mp m),
    ⟨es,τ,A,B,by rw [routed.saved];exact tape,pad,cert,covers⟩,exact_⟩

private theorem initial_editWindow_runs (rep : CoreRep D r I K u cost h) (fixed : ∀ d, ChordInput r h d)
    (edit : PerturbedEdit I K b p xs J G false) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) false xs) :
    ∃ t v x data a lo hi zs u', (editSidesRoutine false).Runs s t
      (C_edit * (1+xs.length)) (C_core * volume I + C_edit_space*(1+xs.length) + f.keys.card) ∧
      (∀ d, Chords x d) ∧ EditWindow r I J K G b false p xs u u' f x data a lo hi zs v t := by
  obtain ⟨t,v,x,data,a,lo,hi,zs,u',go,both,side⟩ := initial_replacementSides_runs rep fixed edit part cur root input
  have out : EditSides _ _ _ _ _ _ false _ _ _ _ _ _ _ _ _ _ _ _ _ := side
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.routed.result
  obtain ⟨cache,acc⟩ := out.definitions edit
  refine ⟨t,v,x,data,a,lo,hi,zs,u',go.mono ?_ ?_,both,out,out.routed,cache,acc,route.small,?_,?_⟩
  · rw [Nat.mul_add C_edit,Nat.mul_one,Nat.mul_comm xs.length]
    exact Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_right _ (le_max_right ..))
  · rw [C_edit_space,Nat.mul_add];omega
  · rw [out.routed.archives,out.routed.archives];exact route.reserve
  filter_upwards [out.fringeFacts edit,out.pivot_eval edit] with τ facts eq
  obtain ⟨view,old,rest⟩ := facts
  exact ⟨view,old.trans eq,rest⟩

end CutList

open CutList SideQueue RetireQueue
private theorem initial_editRetireRoutine_runs (rep : CoreRep D r I K u cost h) (fixed : ∀ d, ChordInput r h d)
    (edit : PerturbedEdit I K b p xs J G false) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) false xs) :
    ∃ t w v y x data a lo hi zs u', (editRetireRoutine false).Runs s t w
      (C_core * volume I + C_edit_space * (1+xs.length) + f.keys.card) ∧
      (∀ d, Chords x d) ∧ EditWindow r I J K G b false p xs u u' f x data a lo hi zs v y ∧
      (RetireQueue.stage b).Runs y t (fixedCost + archiveReserve (side zs b) + 39) y.size ∧
      Stationary x data r b a lo hi zs f v y t ∧
      w + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
        archiveReserve (side zs (!b)) ≤ x.reserve + (C_edit + fixedCost + 46) * (1+xs.length) := by
  let post := fun t w => ∃ v y x data a lo hi zs u',
    (∀ d, Chords x d) ∧ EditWindow r I J K G b false p xs u u' f x data a lo hi zs v y ∧
    (RetireQueue.stage b).Runs y t (fixedCost + archiveReserve (side zs b) + 39) y.size ∧
      Stationary x data r b a lo hi zs f v y t ∧
    w + 5 + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
      archiveReserve (side zs (!b)) ≤ x.reserve + (C_edit + fixedCost + 46) * (1+xs.length)
  obtain ⟨t,w,run,out⟩ := dispatchEdit_runs (post:=post)
    (P:=fun d => .seq (win 8) (editSidesRoutine false) (stage d))
    (peak:=C_core * volume I + C_edit_space * (1+xs.length) + f.keys.card) rep edit part cur
    (by
      intro q hp pos pkt top
      obtain ⟨y,v,x,data,a,lo,hi,zs,u',one,both,first⟩ := CutList.initial_editWindow_runs (s:=q) rep fixed edit
        (by rw [hp];exact part) (pos.trans cur) (top.trans root) (by rw [pkt];exact input)
      obtain ⟨t,two,last⟩ := stage_runs first
      refine ⟨t,_,(Routine.seq_runs (win 8) one two).mono le_rfl (max_le le_rfl one.output_size),
        v,y,x,data,a,lo,hi,zs,u',both,first,two,last,?_⟩
      exact total (a:=C_edit) (d:=fixedCost) (n:=xs.length) last.balance)
  obtain ⟨_,_,_,_,_,_,_,_,_,both,first,two,last,bound⟩ := out
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,run,both,first,two,last,bound⟩

open Filter TaggedLane
private theorem initial_guardedEditRoutine_runs (rep : CoreRep D r I K u cost h) (fixed : ∀ d, ChordInput r h d)
    (edit : PerturbedEdit I K b p xs J G false) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) false xs) :
    ∃ t w v y x data a lo hi zs u', (guardedEditRoutine false).Runs s t w
      (C_core * volume I + C_edit_space * (1+xs.length) + f.keys.card) ∧
      (∀ d, Chords x d) ∧ GuardedEdit r I J K G b false p xs u u' f x data a lo hi zs v y t ∧
      w + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
        archiveReserve (side zs (!b)) ≤ x.reserve + (C_edit + fixedCost + 46 + 8) * (1+xs.length) := by
  obtain ⟨m,w,v,y,x,data,a,lo,hi,zs,u',one,both,out,retire,st,pay⟩ :=
    initial_editRetireRoutine_runs rep fixed edit part cur root input
  obtain ⟨t,two,rd⟩ := SearchBounds.setup_runs m
  have done := st.setup rd
  exact ⟨t,w+1+7,v,y,x,data,a,lo,hi,zs,u',
    (Routine.seq_runs (win 8) one two).mono le_rfl (max_le le_rfl one.output_size),
    both,⟨out,done,⟨m,retire,st,rd.heap⟩,fun _ mem ne => (out.routed.names.survivor _ mem ne).1,done.paths out,
      History.bracketed out edit,rd.bounds,done.waiting out edit⟩,withSetup pay⟩

open Opening
private theorem initial_frontWindowRoutine_physical (rep : CoreRep D r I K u cost h) (fixed : ∀ d, ChordInput r h d)
    (edit : PerturbedEdit I K b p xs J G false) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (dir : DirStored10 D f I.points) (input : Supplied D f ((mainBank s).reg 1) false xs) :
    ∃ t w v q mid x data a lo hi zs ys u' m gone,
      (frontWindowRoutine false).Runs s t w
        (C_core * volume I + C_win_space * (1+xs.length) + f.keys.card) ∧
      (∀ d, Chords x d) ∧ Scanned r I J K G b false p xs u u' f x data a lo hi zs ys v q mid t m gone ∧
      DirStored10 D t.heap I.points ∧
      w + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
        archiveReserve ys ≤ x.reserve + (2674 + (C_edit + fixedCost + 46 + 8)) * (1+xs.length) +
          surcharge m := by
  obtain ⟨mid,w,v,q,x,data,a,lo,hi,zs,u',one,both,out,pay⟩ :=
    initial_guardedEditRoutine_runs rep fixed edit part cur root input
  obtain ⟨t,ys,m,gone,two,save,batch,log⟩ := openWindowRoutine_runs out
  have frame := physical out save batch log
  refine ⟨t,2674+w,v,q,mid,x,data,a,lo,hi,zs,ys,u',m,gone,
    (Routine.seq_runs (win 8) one two).mono (by omega) (max_le le_rfl one.output_size),
    both,⟨out,batch,log,save,frame,paths out log,fun _ mem => batch.uniform out.station.uniform mem,
      History.present out,two,by rw [log.count,out.station.released.1],batch.reserve⟩,
      ⟨?_,dir.2⟩,batch.bill pay⟩
  obtain ⟨_,_,_,_,sp,sep,_⟩ := frame.frame
  intro z mz
  obtain ⟨row,lk,l,r⟩ := dir.1 _ mz
  have ne := Finmap.mem_of_lookup_eq_some lk
  rw [sp.eq,Finmap.lookup_union_right (show D.base z ∉ _ from
    fun hit => sp.sep _ hit (Finmap.mem_union.mpr (.inr ne))),
    Finmap.lookup_union_right (show D.base z ∉ _ from fun hit => sep _ hit ne)]
  exact ⟨row,lk,l,r⟩

end DCH.Unified.Merger.DisjointCoreWindow

namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open Opening SideQueue CutList RetireQueue SearchBounds
open DCH.JoinDelete.Physical (Directory)
variable {s : Mem} {f : Heap} {r : ℕ} {b : Bool} {I J : Inputs} {K G : Finset Point}
  {p : Point} {xs : List Point} {u : Name}

theorem reachable_initial_scan {D : Directory} {cost : ℕ} {h : Heap}
    (rep : CoreRep D r I K u cost h) (fixed : ∀ d, ChordInput r h d)
    (edit : PerturbedEdit I K b p xs J G false)
    (part : Split s.heap h f) (cur : (mainBank s).reg 0 = .ptr (u p))
    (root : (mainBank s).reg 9 = .ptr r) (dir : DirStored10 D f I.points)
    (input : Supplied D f ((mainBank s).reg 1) false xs) :
    ∃ scan : ReachableScan D r I J K G u b false p xs f s, ∀ d, Chords scan.x d := by
  obtain ⟨t,work,v,q,mid,x,data,a,lo,hi,zs,ys,u',m,gone,run,both,out,directory,paid⟩ :=
    initial_frontWindowRoutine_physical rep fixed edit part cur root dir input
  obtain ⟨patch⟩ := lane_patch out
  refine ⟨⟨t,work,v,q,mid,x,data,a,lo,hi,zs,ys,u',m,gone,patch,run,out,directory,
    scan_frame out,scan_releases out,scan_history out edit patch,
    ?_,scanned_payment_iff out work⟩,both⟩
  exact charge_bound paid (scanned_surcharge out)

private theorem initial_call (p : Point) :
    ∃ (d : Directory) (r k : ℕ) (u : Name) (h f : Heap) (s : Opening.Mem),
      CoreRep d r (single p) ∅ u k h ∧ (∀ d, ChordInput r h d) ∧ Split s.heap h f ∧
      (mainBank s).reg 0 = .ptr (u p) ∧ (mainBank s).reg 9 = .ptr r ∧
      DirStored10 d f (single p).points ∧ Supplied d f ((mainBank s).reg 1) false [] := by
  let d : Directory := ⟨fun _ => 0,fun _ => 0,fun _ => none⟩
  let base : Row := fun i => if i.val = 0 then .scalar p.1 else .scalar p.2
  let pkt : Row := fun i => if i.val = 0 then .ptr 0 else .nil
  let f := ((∅ : Heap).insert 1 pkt).insert 0 base
  let start : Store R_core 10 := ⟨fun i => if i.val = 1 then .ptr 1 else .nil,f⟩
  have ds : DirStored10 d f (single p).points := by
    rw [show (single p).points = {p} by simp [single,Inputs.points]]
    refine ⟨?_,by simp⟩
    intro q m
    rw [Finset.mem_singleton.mp m]
    exact ⟨base,Finmap.lookup_insert _,rfl,rfl⟩
  have read : f.lookup 1 = some pkt := by
    unfold f
    rw [Finmap.lookup_insert_of_ne _ (by decide : (1:ℕ) ≠ 0),Finmap.lookup_insert]
  obtain ⟨t,r,u,k,h,_,_,_,rep,out,_,fixed⟩ := SpineFront.createCore_with_chords d (single p)
    start f [] [1] (single_legal p).1 rfl ds rfl ⟨rfl,pkt,read,rfl,rfl⟩ (by simp) (by simp)
  obtain ⟨_,_,_,sep,_⟩ := out.parts
  let s : Opening.Mem := ⟨fun i => if i.val = 0 then .ptr (u p) else
    if i.val = 9 then .ptr r else .nil,h ∪ f⟩
  refine ⟨d,r,k,u,h,f,s,rep,fixed,⟨rfl,sep⟩,rfl,rfl,ds,?_⟩
  exact fun _ => ⟨[],rfl,by simp [DirStored10]⟩

end DCH.Unified.Merger.PhysMergerStep

namespace DCH.Unified.Merger.TwoPhaseEngine
open PhysMergerStep DisjointCoreWindow

theorem initial_scan (p : Point) :
    ∃ D r u f s, ∃ scan : deleted D r u p f s, ∀ d, Chords scan.x d := by
  obtain ⟨D,r,k,u,h,f,s,rep,fixed,sp,cur,root,dir,input⟩ := initial_call p
  obtain ⟨scan,both⟩ := reachable_initial_scan rep fixed (single_delete p) sp cur root dir input
  exact ⟨D,r,u,f,s,scan,both⟩

end DCH.Unified.Merger.TwoPhaseEngine
