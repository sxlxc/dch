module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedNames
public import DCH.Unified.Merger.DisjointCoreWindow.ResidentSites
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

def replacementClip : Routine R_win 10 :=
  .seq (win 8) prepareMarked (.seq (win 8) dropAndLink retireMarked)

structure ReplacementOutput (r : ℕ) (I J : Inputs) (K G : Finset Point)
    (b : Bool) (xs : List Point) (f : Heap) (x data : Data) (a : Anchors)
    (lo hi : Loc) (z : Store R_win 10) : Prop where
  graph : ∃ old, Graph x r old
  logical : ∃ name, Logical x I K name
  splice : ∀ᶠ τ in levels, ∃ view,
    TestCase x b a lo hi τ (painted τ I K) ((painted τ J G).side b).toFinset view ∧
    view.fresh = (packet false b xs).map (TaggedPoint.eval τ)
  near : DisjointCoreFront.Neighbors x b a lo hi
  hull : z.reg (win 20) = a.preHull ∧ z.reg (win 21) = a.postHull
  selection : ∀ i, selected z i ↔ relevant x lo a.pivot hi i
  owners : AllOwners x b a lo hi (packet false b xs)
  result : ∃ t core saved g gone, Split z.heap g (retained x a ∪ (saved ∪ f)) ∧ saved.Disjoint f ∧
    (retained x a).Disjoint (saved ∪ f) ∧
    Split t.heap core (retained x a ∪ (saved ∪ f)) ∧ Clipped r x b gone t z core g ∧
    MarkedLanes x data r b a I J K G gone z g ∧ Chains g (exteriorIds z x) ∧ QueueInput x z g ∧
    (∃ old, Graph x r old ∧ Contents x old g) ∧
    (∃ τ A B, TieBookWrapper.Padded A B ∧ Certificate τ B x ∧
      Snapshot x τ lo a.pivot hi saved (z.reg (win 19))) ∧
    gone.card ≤ 1 ∧ (gone.Nonempty → xs = []) ∧
    (∀ c ∈ gone, ∀ q ∈ x.lane b, q ≠ a.pivot → q.shortcut ≠ some c.addr) ∧
    ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset

theorem replacementClip_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G false) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) false xs) :
    ∃ z x data a lo hi, replacementClip.Runs s z
      (57093 + xs.length * (208 + 3 * predClock polyOrient))
      (C_core * volume I + f.keys.card + 13 + 4*xs.length) ∧
      (∃ u', LaneNames I J G b false p xs u u' x a lo hi z.heap) ∧
      ReplacementOutput r I J K G b xs f x data a lo hi z := by
  obtain ⟨y,s',x,a,lo,hi,first,marked,owners,v,w,saved,tab,st,_⟩ :=
    prepareMarked_runs rep edit part cur root input
  obtain ⟨_,_,model⟩ := cleanLane_runs st edit input
  have chords := model.input_chords fixed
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
    marked_names st post sp split clip empty model,⟨_,live.graph⟩,⟨_,prep.logic⟩,
    splice_geometry model edit,prep.near,
    ⟨(clip.regs 20).trans post.hull.1,(clip.regs 21).trans post.hull.2⟩,
    fun i => (same i).trans ((selection_after st post i).trans (st.stage.selection i)),
    owners,t,core,saved,g,gone,split,st.apart,post.dis,sp,clip,lanes,
    by rw [ids];exact clip.archives live.graph frame.chains,
    marked_queue st post sp clip,marked_contents st post sp clip,
    ⟨τ,A,B,pad,cert,by rw [clip.regs,post.saved];exact snap⟩,safe.1,empty,safe.2.2,eq⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
