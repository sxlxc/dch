module
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateReads
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateSource
public import DCH.Unified.Merger.TwoPhaseEngine.PhaseTwoEngine
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp Overlay CertRefine Fusion Refine ArchiveWindow
open scoped Classical

variable {S T : Finset Point} {L H : Finset Shortcut} {tab : CandidateTable T}
  {blocks : List (HeldSegment S L tab)} {b : Bool} {τ : Params} {base f : Heap} {x : Data}
  {ys zs : List SiteData} {start v : State} {regs : Fin R_win → Word}
  {raw : List (SiteBand S T H)} {j : Refine.Job T S L} {js : List (Refine.Job T S L)}

theorem from_jobs (models : blocks.Forall₂ (CandidateModels (!b) τ) ys)
    (m : j ∈ jobs blocks ys) :
    ∃ block ∈ blocks, ∃ z, j = initialJob block z ∧ CandidateModels (!b) τ block z := by
  rw [jobs,List.mem_reverse] at m
  induction models with
  | nil => cases m
  | cons model _ ih =>
    rw [List.zipWith_cons_cons] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,_,rfl,model⟩
    obtain ⟨a,ma,rest⟩ := ih m
    exact ⟨a,.tail _ ma,rest⟩

theorem Repaired.widths {h : Heap} {w : Word} {mode rel} (d : Repaired raw)
    (stack : CoalescingStack mode base rel h w raw.reverse zs blocks.reverse) :
    ∀ block ∈ blocks, block.a.point.1 < block.b.point.1 := by
  intro block m
  have cols := stack.models.2
  simp only [List.reverse_reverse] at cols
  have pos := List.mem_map_of_mem (f:=Seeding.columns) m
  rw [cols] at pos
  obtain ⟨band,mem,eq⟩ := List.mem_filterMap.mp pos
  have lt := (d.complete.1.restrictions _ (List.mem_filter.mp mem).1).2.2.1
  cases band with
  | ordinary => cases eq
  | reversed p q =>
    cases p with
    | cut => cases eq
    | equality e =>
    cases q with
    | cut => cases eq
    | equality a =>
      obtain ⟨lo,hi⟩ := Prod.mk.inj (show (e.point.1,a.point.1) = (block.a.point.1,block.b.point.1)
        from Option.some.inj eq)
      rw [←lo,←hi];exact lt

theorem Constructed.ready (built : Constructed x b τ base zs blocks start regs v ys)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (pin : PinnedLane x base b) (cache : ∀ a ∈ x.lane b, Access.Cache base a)
    (widths : ∀ block ∈ blocks, block.a.point.1 < block.b.point.1)
    (layout : Refine.Layout f v (jobs blocks ys) []) (eq : jobs blocks ys = j::js) :
    Nonempty (PayloadQuery j.state j.a j.d) ∧ ∃ w g n, Source x b τ v j w g n := by
  obtain ⟨info,⟨g,kept,stack,found⟩,_⟩ := built
  obtain ⟨block,m,z,rfl,model⟩ := from_jobs info.models (by rw [eq];exact List.mem_cons_self)
  have same := (jobs_sites info.models).1
  rw [eq,List.map_cons] at same
  have rev : ys = (js.map Refine.Job.z).reverse ++ [z] := by
    rw [←List.reverse_reverse ys,←same,List.reverse_cons];rfl
  have pos := info.head
  rw [←same] at pos
  have mem : z ∈ ys.reverse := by rw [←same];exact List.mem_cons_self
  obtain ⟨sub,_,lines⟩ := found z (List.mem_reverse.mp mem)
  have flag := (info.flags z mem).2
  rw [rev] at stack
  have nd := layout.2.1
  rw [eq,footprint,List.append_nil,List.map_cons,List.flatMap_cons] at nd
  exact candidate_source stack pos info.zero flag model (widths block m) (.inl rfl)
    ((pin.equality_reads cache model).mono kept.rows.1)
    (fun _ => candidate_neighbors chain model sub) (List.nodup_append.mp nd).1 lines

end DCH.Unified.Merger.TwoPhaseEngine.Second
