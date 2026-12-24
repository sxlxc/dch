module
public import DCH.Unified.Merger.DisjointCoreWindow.LowerGeometry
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

def demotionSides : Routine R_win 10 :=
  .seq (win 8) prepareAndClearOwnersRoutine
    (.seq (win 8) scrubAndTrim (.seq (win 8) lowerClip queueSides))

structure DemotionSides (r : ℕ) (I J : Inputs) (K G : Finset Point)
    (b : Bool) (p : Point) (xs : List Point) (u : Name) (f : Heap) (x data : Data)
    (a : Anchors) (lo hi : Loc) (zs : List SiteData) (s t : Store R_win 10) : Prop where
  names : LaneNames I J G b true p xs u u x a lo hi t.heap
  hull : t.reg (win 20) = a.preHull ∧ t.reg (win 21) = a.postHull
  activateSide : ∀ d, ∃ w, (activate d).Runs t w 33 t.size ∧ w.heap = t.heap ∧ Active t w zs d
  owners : AllOwners x b a lo hi (packet true b xs)
  selection : ∀ i, selected s i ↔ relevant x lo a.pivot hi i
  near : DisjointCoreFront.Neighbors x b a lo hi
  pivot : a.pivot.point = real K b p
  splice : ∀ᶠ τ in levels, ∃ view,
    TestCase x b a lo hi τ (painted τ I K) ((painted τ J G).side b).toFinset view ∧
    view.fresh = (packet true b xs).map (TaggedPoint.eval τ)
  original : ∃ old, Graph x r old ∧ Logical x I K u
  result : ∃ core g saved, Split t.heap g (saved ∪ f) ∧ saved.Disjoint f ∧ Routed x s t core g zs ∧
    DemotedLanes x data r b a I J K G {s with heap := t.heap} g ∧
    (∀ d, ∀ q ∈ side zs d, ClosedSite x g q) ∧
    (∀ d, ∀ q ∈ data.archive d, ClosedSite x g q) ∧
    Chains g (exteriorIds s x) ∧
    (∃ es τ A B, SavedTape saved (t.reg (win 19)) es ∧ TieBookWrapper.Padded A B ∧
      Certificate τ B x ∧ ∀ view : SpliceView, view.old = a.pivot.eval τ →
      view.leftEnd = some (lo.eval τ) → view.rightEnd = some (hi.eval τ) →
      ∀ e ∈ savedEntries x lo a.pivot hi τ B view, e ∈ (es.map cells).map projected) ∧
    ∀ᶠ τ in levels, expired x τ b ((painted τ J G).side b).toFinset = ∅

theorem demotionSides_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G true) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) true xs) :
    ∃ t v x data a lo hi zs, demotionSides.Runs s t (60317 + 3 * predClock polyOrient)
      (C_core * volume I + f.keys.card + 12) ∧
      DemotionSides r I J K G b p xs u f x data a lo hi zs v t := by
  obtain ⟨v,x,a,lo,hi,one,stage⟩ := prepareAndClearOwnersRoutine_runs rep edit part cur root
  obtain ⟨y,w,saved,tab,two,st⟩ := scrubAndTrim_runs stage
  obtain ⟨_,_,model⟩ := cleanLane_runs st edit input
  have chords := model.input_chords fixed
  obtain ⟨z,core,three,sp,post,empty⟩ := lowerClip_runs st model edit chords
  obtain ⟨_,graph,contents⟩ := lower_contents st post
  obtain ⟨t,g,zs,last,after,routed⟩ := queueSides_runs (lower_queue st post) sp graph
  obtain ⟨data,lanes⟩ := lower_data st model edit chords post sp after routed empty
  obtain ⟨_,_,_,_,prep,_⟩ := stage.history
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,τ,A,B,pad,cert,snap⟩ := st.history
  obtain ⟨es,tape,cov⟩ := snap.covers graph pad cert prep.near
  have keys : t.heap.keys = y.heap.keys := by
    simp only [after.eq,st.heap.eq,Finmap.keys_union,routed.log.keys,post.keys st.pivot.1]
  have moved := contents.rewire graph routed.log routed.order
  have run := Routine.seq_runs (win 8) one (Routine.seq_runs (win 8) two
    (Routine.seq_runs (win 8) three last))
  refine ⟨t,z,x,data,a,lo,hi,zs,run.mono (by omega)
    (max_le le_rfl (max_le one.output_size (max_le (two.output_size.trans one.output_size)
      (three.output_size.trans (two.output_size.trans one.output_size))))),
    lower_names st model edit keys,
    ⟨routed.hull.1.trans post.hull.1,routed.hull.2.trans post.hull.2⟩,
    activate_runs routed.heads,allOwners model edit,
    fun i => (lower_selection st post i).trans (stage.selection i),prep.near,prep.point,
    splice_geometry model edit,⟨_,graph,prep.logic⟩,
    core,g,saved,after,st.apart,routed,lanes,fun _ _ m => moved.queued graph routed.order m,?_,
    routed.log.archives routed.order (lower_frame st post).2.1,
    ⟨es,τ,A,B,?_,pad,cert,cov⟩,empty⟩
  · intro d q m
    rw [lanes.archives] at m
    have sub := (List.mem_filter.mp m).1
    apply moved.closed graph
    cases d <;> simp [Data.both,sub]
  rw [routed.saved,post.keep 19 (by decide) (by decide) (by decide)];exact tape

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
