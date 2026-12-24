module
public import DCH.Unified.Merger.SpineCore.Interval
public import DCH.Unified.Merger.SpineCore.Representation
public import DCH.Unified.Merger.PhysMergerStep.Alignment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreWindow PhysMergerStep

variable {x : Data} {g h : Heap} {c : Columns} {τ : Params} {b : Bool}
  {S V T : Finset Point} {H L : Finset Shortcut} {tab : CandidateTable S}
  {a e : SiteEnd S V H} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {rows : List (Bool × SiteData)}

private theorem aligned_interval (sites : Sites tab a e)
    (fw : Reflects τ S V H (History.plain x (!b)) c)
    (bw : Reflects τ V S L (History.plain x b) c)
    (one : stream false rows ⊆ History.plain x (!b)) (two : stream true rows ⊆ History.plain x b)
    (al : List.Forall₂ (HistoricalRow τ view L) sites.bands rows) :
    Interval c a.point.1 e.point.1 (rows.map Prod.snd) := by
  induction sites generalizing rows with
  | done => cases al;exact .done
  | step cell tail ih =>
    cases al with
    | @cons _ pair _ more hd rest =>
      rcases pair with ⟨flag,z⟩
      cases cell with
      | forward p q =>
        cases flag
        · obtain ⟨low,high,_⟩ := hd
          obtain ⟨a',e'⟩ := fw z (one List.mem_cons_self) _ _ low high
          refine .step a' ?_
          rw [e']
          exact ih (fun _ m => one (.tail _ m)) two rest
        contradiction
      | reverse i j =>
        cases flag
        · contradiction
        obtain ⟨i',j',le,ri,_,low,high,_⟩ := hd
        obtain ⟨a',e'⟩ := bw z (two List.mem_cons_self) (.equality i') (.equality j') low high
        refine .step (a'.trans (congrArg Prod.fst le)) ?_
        rw [e'.trans (congrArg Prod.fst ri)]
        exact ih one (fun _ m => two (.tail _ m)) rest

theorem SpineOverlay.sub (a : SpineOverlay x g h)
    (one : stream false rows ⊆ History.plain x (!b)) (two : stream true rows ⊆ History.plain x b) :
    rows.map Prod.snd ⊆ spine x := by
  intro z m
  obtain ⟨⟨flag,w⟩,n,rfl⟩ := List.mem_map.mp m
  have inc (d) : History.plain x d ⊆ spine x := by rw [← a.streams];exact fun _ m => (List.mem_filter.mp m).1
  cases flag
  · exact inc _ (one (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨n,rfl⟩,rfl⟩))
  exact inc _ (two (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨n,rfl⟩,rfl⟩))

structure Slab (x : Data) (b : Bool) (c : Columns)
    (w : History.Guarded τ S V T H L (History.plain x (!b)) (History.plain x b) view l r own)
    (rows : List (Bool × SiteData)) : Prop where
  aligned : List.Forall₂ (HistoricalRow τ view L) w.faces.part.live.bands rows
  size : 1 ≤ rows.length ∧ rows.length ≤ 24
  count : (stream true rows).length = History.reverseCount w.faces.part.live.bands
  forward : ∃ pre post, History.plain x (!b) = pre ++ (stream false rows ++ post)
  backward : ∃ pre post, History.plain x b = pre ++ (stream true rows ++ post)
  tiles : Interval c w.faces.p.point.1 w.faces.q.point.1 (rows.map Prod.snd)
  contiguous : ∃ pre post, spine x = pre ++ (rows.map Prod.snd ++ post)

theorem slab_exists (a : SpineOverlay x g h) (ord : Ordered x c)
    (fw : Reflects τ S V H (History.plain x (!b)) c)
    (bw : Reflects τ V S L (History.plain x b) c)
    (w : History.Guarded τ S V T H L (History.plain x (!b)) (History.plain x b) view l r own)
    (visible : view.old ∈ upperVertices (S ∪ V : Finset Point)) :
    ∃ rows, Slab x b c w rows := by
  obtain ⟨rows,al,lo,hi,⟨p,q,f⟩,⟨u,v,t⟩,n⟩ := historical_rows w visible
  have one : stream false rows ⊆ History.plain x (!b) := by
    rw [f];exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  have two : stream true rows ⊆ History.plain x b := by
    rw [t];exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  have it := aligned_interval w.faces.part.live fw bw one two al
  exact ⟨rows,al,⟨lo,hi⟩,n,⟨p,q,f⟩,⟨u,v,t⟩,it,it.contiguous ord (a.sub one two)⟩

end DCH.Unified.Merger.SpineCore
