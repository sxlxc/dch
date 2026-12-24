module
public import DCH.Unified.Merger.DisjointCoreWindow.ExteriorOrientation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath

open DCH.JoinDelete.Physical (Directory)
open Scrubbing

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}
open WindowQueue CutList Filter

theorem after_clip {core g saved : Heap} {gone : Finset Cut} {w : Store R_win 10}
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi w)
    (q : Queued x r b flip a lo hi w v f zs) (clip : Clipped r x b gone v t core g)
    (sp : Split v.heap core (saved ∪ f)) (part : Split t.heap g (saved ∪ f))
    (frame : QueueFrame x r b flip a lo hi v core saved)
    (prior : QueuedOutput r I J G u u' b flip p xs f x a lo hi zs v)
    (del : gone.Nonempty → xs = [] ∧ flip = false) :
    TaggedLanes t.heap J G ∧ LaneNames I J G b flip p xs u u' x a lo hi t.heap := by
  rcases gone.eq_empty_or_nonempty with empty|m
  · rw [clip.unchanged empty];exact ⟨prior.lanes,prior.names⟩
  obtain ⟨rfl,rfl⟩ := del m
  refine ⟨clip.deleted out q sp part frame,?_,prior.names.lowered,prior.names.other,?_⟩
  · intro a' mem ne
    obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
    obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
    obtain ⟨z,mz,pt,addr⟩ := prep.logic.names a' mem
    have diff : z ≠ a.pivot := by
      intro eq;rw [eq,prep.point] at pt;exact ne (congrArg TaggedPoint.pt pt.symm)
    obtain ⟨_,_,⟨_,rd,_⟩,_⟩ := clip.old_live out q sp part (inAll mz) diff
    have eq := (prior.names.survivor a' mem ne).1
    exact ⟨eq,by rw [eq,← addr];exact Finmap.mem_of_lookup_eq_some rd⟩
  obtain ⟨l,r,vs,span,pts,_,src,names,low⟩ := prior.names.edit
  exact ⟨l,r,vs,span,pts,by simp [show vs = [] by simpa [packet] using pts],src,names,low⟩

structure CenterOutput (r : ℕ) (I J : Inputs) (G : Finset Point) (u u' : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (f : Heap)
    (x : Data) (a : Anchors) (lo hi : Loc) (zs : List SiteData) (t : Store R_win 10) : Prop where
  lanes : TaggedLanes t.heap J G
  names : LaneNames I J G b flip p xs u u' x a lo hi t.heap
  hull : t.reg (win 20) = a.preHull ∧ t.reg (win 21) = a.postHull
  oriented : OrientedHits x
  selection : ∀ i, selected t i ↔ relevant x lo a.pivot hi i
  facing : FacingClear x b a.pivot t
  span : PacketSpan t J G b flip lo hi xs
  head : t.reg (win 1) = front (zs.map SiteData.addr)
  small : zs.length ≤ 32
  unique : (zs.flatMap Cursor.keys).Nodup
  reserve : archiveReserve (exterior t (x.archive false)) +
    archiveReserve (exterior t (x.archive true)) + archiveReserve zs = x.reserve
  result : ∃ v core saved g gone, QueuedOutput r I J G u u' b flip p xs f x a lo hi zs v ∧
    Split v.heap core (saved ∪ f) ∧ QueueFrame x r b flip a lo hi v core saved ∧
    Split t.heap g (saved ∪ f) ∧ saved.Disjoint f ∧
    Rows g zs ∧ Chains g (exteriorIds t x) ∧ Clipped r x b gone v t core g ∧
    Indices x b flip a r gone t g ∧ NoExterior x t b gone ∧
    (∃ es, SavedTape saved (t.reg (win 19)) es) ∧
    (gone.card ≤ 1 ∧ (gone.Nonempty → xs = [] ∧ flip = false) ∧
      ∀ c ∈ gone, ∀ z ∈ x.lane b, z ≠ a.pivot → z.shortcut ≠ some c.addr) ∧
    ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset

def queuedCenterRoutine (flip : Bool) : Routine R_win 10 :=
  .seq (win 8) (queuedSpliceRoutine flip) centerClipRoutine

def C_center : ℕ := 58292 + probeCost

theorem queuedCenterRoutine_trace (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t u' x a lo hi zs, (queuedCenterRoutine flip).Runs s t
      (C_center * (1+xs.length)) (C_core * volume I + C_queue_space * (1+xs.length) + f.keys.card) ∧
      CenterOutput r I J G u u' b flip p xs f x a lo hi zs t ∧
      ∃ w v, CleanSplice D r I K u cost b p xs J G flip ((mainBank s).reg 1) h f x a lo hi w ∧
        Queued x r b flip a lo hi w v f zs := by
  obtain ⟨v,_,u',x,a,lo,hi,zs,first,_,out,q⟩ := queuedSplice_runs rep fixed edit part cur root input
  obtain ⟨core,saved,sp,dis,rows,paths,frame⟩ := q.finalFrame
  obtain ⟨t,g,gone,second,after,clip,exact_⟩ := centerClip_runs out.splice q edit sp frame
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.splice.state
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨es,_,_,_,tape,_⟩ := frame.tape
  have chords := out.chords
  have prior := q.output out
  have safe := safe_removal out.splice edit chords exact_
  obtain ⟨lanes,names⟩ := after_clip out.splice q clip sp after frame prior safe.2.1
  have same := keep_selected (v:=v) (s:=t) (fun i _ => clip.regs i)
  have ext (d) : exterior t (x.archive d) = exterior v (x.archive d) := by simp [exterior,same]
  have ids : exteriorIds t x = exteriorIds v x := by funext d;exact congrArg _ (ext d)
  refine ⟨t,u',x,a,lo,hi,zs,(Routine.seq_runs (win 8) first second).mono ?_
    (max_le le_rfl first.output_size),⟨lanes,names,⟨(clip.regs 20).trans prior.hull.1,
      (clip.regs 21).trans prior.hull.2⟩,orientedHits prep.logic,fun i => (same i).trans (prior.selection i),
    by unfold FacingClear;rw [ext];exact prior.facing,?_,(clip.regs 1).trans prior.head,prior.small,
    Cursor.queue_unique live.graph prior.order,by rw [ext,ext];exact prior.reserve,
    v,core,saved,g,gone,prior,sp,frame,after,dis,clip.queue live.graph rows prior.order,
    by rw [ids];exact clip.archives live.graph paths,clip,clip.indices out.splice q sp after,
    no_exterior out.splice edit q frame clip exact_,⟨es,by rw [clip.regs];exact tape⟩,safe,exact_⟩,_,_,out.splice,q⟩
  · unfold C_center C_queue
    rw [Nat.add_mul, Nat.mul_add probeCost, Nat.mul_one]
    omega
  obtain ⟨l,r,w,e,pre,vs,post,j,pts,src,path⟩ := q.packetSpan out.splice
  refine ⟨(clip.regs 17).trans l,(clip.regs 18).trans r,(clip.regs 22).trans w,
    (clip.regs 23).trans e,pre,vs,post,j,pts,src,
    clip.tagged (ready out.splice q sp frame) sp after ⟨_,frame.header,?_⟩ path⟩
  intro n
  change front ((x.lane false).map Loc.addr) ≠ Word.scalar n
  unfold front
  cases ((x.lane false).map Loc.addr).head? <;> simp [optPtr]

theorem queuedCenterRoutine_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t u' x a lo hi zs, (queuedCenterRoutine flip).Runs s t
      (C_center * (1+xs.length)) (C_core * volume I + C_queue_space * (1+xs.length) + f.keys.card) ∧
      CenterOutput r I J G u u' b flip p xs f x a lo hi zs t := by
  obtain ⟨_,_,_,_,_,_,_,run,out,_⟩ := queuedCenterRoutine_trace rep fixed edit part cur root input
  exact ⟨_,_,_,_,_,_,_,run,out⟩

theorem CenterOutput.surviving_hits
    (out : CenterOutput r I J G u u' b flip p xs f x a lo hi zs t) :
    ∃ y : Data, (∀ d, (y.lane d).map Loc.point = source J G d) ∧
      (∀ d, y.archive d = exterior t (x.archive d)) ∧ OrientedHits y ∧
      ∃ g saved, Split t.heap g (saved ∪ f) ∧ (∀ d, Deck g r d (y.cuts d)) ∧
        Chains g (fun d => (y.archive d).map SiteData.addr) ∧ Rows g zs ∧
        (∃ es, SavedTape saved (t.reg (win 19)) es) ∧ y.reserve + archiveReserve zs = x.reserve := by
  obtain ⟨_,_,saved,g,gone,_,_,_,part,_,rows,chains,_,idx,off,tape,_⟩ := out.result
  obtain ⟨l,r',vs,old,_,_,src,_⟩ := out.names.edit
  let y := exteriorData x t b ((l ++ [lo]) ++ vs ++ hi :: r') gone
  refine ⟨y,?_,fun _ => rfl,exterior_oriented out.oriented out.facing off vs
    (by simp [old]),g,saved,part,idx.decks,chains,rows,tape,out.reserve⟩
  intro d
  by_cases e : d = b
  · simpa [y,exteriorData,e] using src
  have h : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  simpa [y,exteriorData,h] using out.names.other

end DCH.Unified.Merger.DisjointCoreWindow
