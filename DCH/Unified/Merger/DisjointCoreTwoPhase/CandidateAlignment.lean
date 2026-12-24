module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.BuiltSpans
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReverseModels
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open Engine Fusion PerturbCmp Overlay
open scoped Classical

variable {side : Bool}

variable {S V T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {w : ArchiveWindow S V T H D} {csp : ℕ} {τ : Params}

def SpanModels (τ : Params) (z : HeldSegment S D tab) (r : ReverseSpan) : Prop :=
  r.lo.matches τ false (.equality z.a) ∧ r.hi.matches τ true (.equality z.b) ∧
    r.vs.map (Loc.eval τ) = closedPart (UpperChain T) z.a.point.1 z.b.point.1

def CandidateModels (side : Bool) (τ : Params) (z : HeldSegment S D tab) (y : SiteData) : Prop :=
  y.lo.matches τ false (.equality z.a) ∧ y.hi.matches τ true (.equality z.b) ∧
    y.inner.map (Loc.eval τ) = closedPart (UpperChain T) z.a.point.1 z.b.point.1 ∧
    y.closed ∧ y.polarity = !side ∧ SplitterFast.fastSplitter.closed y.handle y.entries
      (SplitterIO.allBoth _) y.splitterPhi y.storage

theorem Fusion.Made.aligned {f g : Heap} {a b : Word} {xs ys : List SiteData} {js : List Job}
    {blocks : List (HeldSegment S D tab)} {rs : List ReverseSpan}
    (made : Made side f a b js g xs ys) (packed : rs.Forall₂ PackedSpan js)
    (geom : blocks.Forall₂ (SpanModels τ) rs) : blocks.Forall₂ (CandidateModels side τ) ys := by
  induction made generalizing rs blocks with
  | nil => cases packed;cases geom;exact .nil
  | cons head _ ih =>
    cases packed with
    | cons info packed =>
      cases geom with
      | cons geo geom =>
        obtain ⟨lo,hi,vs,cl,pol⟩ := head.candidate
        refine .cons ⟨?_,?_,?_,cl,pol,head.tree⟩ (ih packed geom)
        · rw [lo,info.2.1];exact geo.1
        · rw [hi,info.2.2.1];exact geo.2.1
        rw [vs,info.1];exact geo.2.2

theorem candidate_direction {blocks : List (HeldSegment S D tab)} {ys : List SiteData}
    (aligned : blocks.Forall₂ (CandidateModels side τ) ys) : ∀ y ∈ ys, y.polarity = !side := by
  induction aligned with
  | nil => simp
  | cons h _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact h.2.2.2.2.1
    exact ih y m

/-- Read the reverse descriptors from the frame, pack all joined sites and
preserve the other sites. The two stack reversals restore block order. -/
theorem packAndFuse_of_spans (side : Bool) {s : State} {f : Heap} {a : Phase.Queue}
    {jobs kept : List SiteData} {rs : List ReverseSpan}
    (plan : w.Plan csp)
    (rows : Mixed f s.heap (saved s (arg 3)) a.done jobs kept)
    (spans : jobs.Forall₂ (AvailableSpan f) rs)
    (geom : plan.core.blocks.Forall₂ (SpanModels τ) rs)
    (zero : saved s (arg 9) = .nil) (start : saved s (cell 31) = .nil) :
    ∃ v js g zs ys k, (packAndFuse side).Runs s v k (s.size + space js) ∧
      Fused side v g js zs ys ∧ Retained f .nil g (saved v (cell 31)) kept.reverse ∧
      jobs.reverse.Forall₂ Represents js ∧ rs.reverse.Forall₂ PackedSpan js ∧
      plan.core.blocks.Forall₂ (CandidateModels side τ) ys.reverse ∧
      (∀ i, i ∈ v.heap ↔ i ∈ f ∨ i ∈ kept.map SiteData.addr ∨ i ∈ owned zs ∨ i ∈ owned ys) ∧
      k + archiveReserve zs + archiveReserve ys + archiveReserve kept.reverse ≤
        archiveReserve a.done + 110*a.done.length + charges js + 13 := by
  obtain ⟨t,js,g,one,sz,out,ret,rep,fee,_,_,packed,_⟩ := packAll_with_spans spans rows zero start
  obtain ⟨v,zs,ys,k,two,built,bank,paid⟩ := packAll_to_fuseAll side out
  have geo := built.cells.aligned packed (List.forall₂_reverse_iff.mpr geom)
  refine ⟨v,js,g,zs,ys,_,(Routine.seq_runs (port 27) one two).mono le_rfl (by omega),built,
    by rw [bank _ (by unfold Protected;decide)];exact ret,rep,packed,?_,?_,by omega⟩
  · simpa using List.forall₂_reverse_iff.mpr geo
  intro i
  rw [built.cells.domain,(ret.lookup i).1,List.map_reverse,List.mem_reverse]
  tauto

end DCH.Unified.Merger.DisjointCoreTwoPhase
