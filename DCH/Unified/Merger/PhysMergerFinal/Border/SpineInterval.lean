module
public import DCH.Unified.Merger.PhysMergerFinal.Border.SpineSplice
public import DCH.Unified.Merger.SpineCore.Interval
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineCore.Init SpineCore.Init.Axis SpineCore.Init.Cross TwoPhaseEngine
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Sequence
variable {x y : Data} {τ : Params} {I A : Inputs} {c : Columns}
  {d e f : Bool} {a b : ℝ} {z : SiteData} {us vs xs ys zs : List SiteData}
  {rows : List (Bool × SiteData)}

open PhysMergerStep Overlay Historical Exchange
variable {S T : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable S} {other : CandidateTable T} {p q : SiteEnd S T H}
  {bs : List (SiteBand S T H)} {sta edit : List SiteData}

def ColumnsFit (c : Columns) (r : Record tab T H) (z : SiteData) :=
  c.lo z = r.lo.point.1 ∧ c.hi z = r.hi.point.1

theorem fit_of_rows {rs : List (Record tab T H)}
    (corr : List.Forall₂ (History.Corresponds τ) rs xs) (reflect : Reflects τ S T H xs c) :
    List.Forall₂ (ColumnsFit c) rs xs := by
  induction corr with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (reflect _ List.mem_cons_self _ _ h.low h.high)
      (ih (fun z m => reflect z (.tail _ m)))

theorem stored_interval (cells : HeldSites tab p q)
    (fit : List.Forall₂ (ColumnsFit c) (stored cells) xs) (next : Interval c q.point.1 a ys) :
    Interval c p.point.1 a (xs ++ ys) := by
  induction cells generalizing xs with
  | done => cases fit;exact next
  | step cell tail ih =>
    cases fit with
    | cons h more =>
      refine .step h.1 ?_
      rw [h.2]
      exact ih more next

private theorem weave_aux {sites : Sites tab p q} (op : Opposite (K:=K) other sites.bands)
    (fw : List.Forall₂ (ColumnsFit c) (inside sites) sta)
    (bw : List.Forall₂ (ColumnsFit c) (outside op) edit) :
    ∃ rows, Weaves op sta edit rows := by
  induction sites generalizing sta edit with
  | done =>
    cases op;cases fw;cases bw
    exact ⟨[],rfl,rfl,rfl⟩
  | step cell tail ih =>
    cases cell with
    | forward =>
      cases op with
      | forward _ _ rest =>
        cases fw with
        | @cons _ z _ _ _ more =>
          obtain ⟨rows,ord,l,h⟩ := ih rest more bw
          exact ⟨(false,z)::rows,congrArg (false :: ·) ord,congrArg (z :: ·) l,h⟩
    | reverse =>
      cases op with
      | reverse _ _ _ _ _ _ cells rest =>
        change List.Forall₂ (ColumnsFit c) (stored cells ++ outside rest) edit at bw
        obtain ⟨block,next,rfl,al,more⟩ := DisjointCoreTwoPhase.Archive.split_rows bw
        obtain ⟨rows,ord,l,h⟩ := ih rest fw more
        refine ⟨block.map (Prod.mk true) ++ rows,?_,?_,?_⟩
        · simp [order,ord,al.length_eq,Function.comp_def,List.map_const']
        · simpa [stream,List.filter_map,Function.comp_def] using l
        simp [stream,List.filter_map,Function.comp_def] at h ⊢
        exact h

theorem weave_interval (sites : Sites tab p q) (op : Opposite (K:=K) other sites.bands)
    (fw : List.Forall₂ (ColumnsFit c) (inside sites) sta)
    (bw : List.Forall₂ (ColumnsFit c) (outside op) edit)
    (woven : Weaves op sta edit rows) :
    Interval c p.point.1 q.point.1 (rows.map Prod.snd) := by
  induction sites generalizing sta edit rows with
  | done =>
    cases op
    have eq : rows = [] := List.map_eq_nil_iff.mp woven.1
    rw [eq];exact .done
  | @step p r q cell tail ih =>
    cases cell with
    | forward =>
      cases op with
      | forward _ _ rest =>
        cases fw with
        | @cons _ z _ _ fit more =>
          obtain ⟨rs,ord,l,h⟩ := weave_aux rest more bw
          have same := woven.unique (ys:=(false,z)::rs)
            ⟨congrArg (false :: ·) ord,congrArg (z :: ·) l,h⟩
          rw [same,List.map_cons]
          refine .step fit.1 ?_
          rw [fit.2]
          exact ih rest more bw ⟨ord,l,h⟩
    | reverse =>
      cases op with
      | reverse e f i j lo hi cells rest =>
        change List.Forall₂ (ColumnsFit c) (stored cells ++ outside rest) edit at bw
        obtain ⟨block,next,rfl,al,more⟩ := DisjointCoreTwoPhase.Archive.split_rows bw
        obtain ⟨rs,ord,l,h⟩ := weave_aux rest fw more
        have same := woven.unique (ys:=block.map (Prod.mk true) ++ rs) (by
          refine ⟨?_,?_,?_⟩
          · simp [order,ord,al.length_eq,Function.comp_def,List.map_const']
          · simpa [stream,List.filter_map,Function.comp_def] using l
          simp [stream,List.filter_map,Function.comp_def] at h ⊢
          exact h)
        rw [same,List.map_append]
        have it := ih rest fw more (rows:=rs) ⟨ord,l,h⟩
        have seq := stored_interval cells al (ys:=rs.map Prod.snd) (a:=q.point.1)
        simp only [SiteEnd.point,lo,hi] at seq
        simpa [Function.comp_def,SiteEnd.point] using seq it

end Sequence

end DCH.Unified.Merger.PhysMergerFinal.Border
