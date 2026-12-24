module
public import DCH.Unified.Merger.TwoPhaseEngine.Ownership
public import DCH.Unified.Merger.SpineCore.Shape
public import DCH.Unified.Merger.SpineCore.Interval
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

open SpineCore (Columns Interval Reflects spine)
open SpineCore.Init.Axis (Shape columns shape)
variable {x : Data} {c : Columns}
  {S V T : Finset Point} {H L : Finset Shortcut} {tab : CandidateTable S}
  {a e : SiteEnd S V H} {view : SpliceView}
  {rows : List (Bool × SiteData)}

theorem aligned_interval (sites : Sites tab a e)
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


theorem scan_shape (scan : ReachableScan D r I J K G u b flip p xs f s) :
    ∀ᶠ τ in levels, Shape τ (painted τ I K) scan.x (columns τ (painted τ I K) scan.x) := by
  obtain ⟨_,logic⟩ := scan.scan.edit.edit.edit.history.1
  filter_upwards [logic.geometry,History.from_logical logic true,supported I.points]
    with τ facts pair sup
  obtain ⟨hs,C,hc⟩ := sup
  have nest : ∃ l r, Rim.Nested (painted τ I K).left.toFinset
      (painted τ I K).right.toFinset l r := by
    unfold painted
    rw [PosState.painted_eq I K hc]
    obtain ⟨l,r,w⟩ := History.wings K logic.legal hs (Finset.Subset.refl _) C
    exact ⟨l,r,w.toNested⟩
  obtain ⟨_,_,n⟩ := nest
  exact shape facts.2.1 facts.1 n pair.some

theorem slab_contiguous (scan : ReachableScan D r I J K G u b flip p xs f s) :
    ∀ᶠ τ in levels, ∀ a : Slab τ (ofScan scan), ∃ pre post, spine scan.x = pre ++ (a.sites ++ post) := by
  filter_upwards [scan_shape scan,scan.scan.edit.guards] with τ sh guard
  intro a
  have fw := sh.bounds b
  have bw := sh.bounds (!b)
  rw [guard.1] at fw
  rw [Bool.not_not,guard.1] at bw
  have sub (d) : stream d a.rows ⊆ History.plain scan.x (if d then b else !b) := by
    obtain ⟨pre,post,eq⟩ := a.source d
    rw [eq]
    exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  have it := aligned_interval a.w.faces.part.live fw bw (sub false) (sub true) a.aligned
  apply it.contiguous sh.order
  have inc (d) : History.plain scan.x d ⊆ spine scan.x := by
    rw [←sh.streams]
    exact fun _ m => (List.mem_filter.mp m).1
  intro z m
  rcases List.mem_append.mp ((collect a.rows).subset m) with n|n
  · exact inc _ (sub false n)
  exact inc _ (sub true n)

end DCH.Unified.Merger.TwoPhaseEngine
