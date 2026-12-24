module
public import DCH.Unified.Merger.PhysMergerStep.ReverseSpan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Set Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {tab : CandidateTable V} {bands : List (SiteBand S V H)}

/-- Read ordinary cells from the stationary archive and reverse cells
from the opposite archive. The bit records which stream owns the row. -/
def HistoricalRow (τ : Params) (view : SpliceView) (L : Finset Shortcut) :
    SiteBand S V H → Bool × SiteData → Prop
  | .ordinary (.normal a b), (false,z) =>
    z.lo.matches τ false a ∧ z.hi.matches τ true b ∧
      z.inner.map (Loc.eval τ) = closedPart (UpperChain S) a.point.1 b.point.1
  | .reversed (.equality e) (.equality f), (true,z) =>
    ∃ i j : EdgeEquality V S L, i.point = e.point ∧ j.point = f.point ∧
      ReverseSpan view i j ∧ z.lo.matches τ false (.equality i) ∧
      z.hi.matches τ true (.equality j) ∧ z.inner = []
  | _, _ => False

def stream (d : Bool) (rows : List (Bool × SiteData)) :=
  (rows.filter fun a => a.1 == d).map Prod.snd

private theorem weave {src : CandidateTable S} {p q : SiteEnd S V H}
    (sites : Sites src p q) (back : Opposite (K:=L) tab sites.bands)
    (fw : List.Forall₂ (History.Corresponds τ) (inside sites) ss)
    (bw : List.Forall₂ (History.Corresponds τ) (outside back) us)
    (spans : ∀ e f : EdgeEquality S V H,
      SiteBand.reversed (.equality e) (.equality f) ∈ sites.bands →
      ∀ i j : EdgeEquality V S L, i.point = e.point → j.point = f.point → ReverseSpan view i j) :
    ∃ rows, List.Forall₂ (HistoricalRow τ view L) sites.bands rows ∧
      stream false rows = ss ∧ stream true rows = us := by
  induction sites generalizing ss us with
  | done =>
    cases back
    cases fw
    cases bw
    exact ⟨[],.nil,rfl,rfl⟩
  | step cell tail ih =>
    have more := fun e f h => spans e f (List.mem_cons_of_mem _ h)
    cases cell with
    | forward a b =>
      cases back with
      | forward _ _ rest =>
        cases fw with
        | @cons _ z _ _ hd tl =>
          obtain ⟨rows,al,l,h⟩ := ih rest tl bw more
          exact ⟨(false,z)::rows,.cons ⟨hd.low,hd.high,hd.points⟩ al,
            congrArg (z :: ·) l,h⟩
    | reverse e f =>
      cases back with
      | reverse _ _ i j x y cells rest =>
        have span := spans e f List.mem_cons_self i j x y
        obtain ⟨c,one⟩ := span.singleton cells
        change List.Forall₂ (History.Corresponds τ) (stored cells ++ outside rest) us at bw
        rw [one,List.singleton_append] at bw
        cases bw with
        | @cons _ z _ _ hd tl =>
          obtain ⟨rows,al,l,h⟩ := ih rest fw tl more
          have nil : z.inner = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro v mv
            have mem := List.mem_map_of_mem (f:=Loc.eval τ) mv
            rw [hd.points] at mem
            obtain ⟨vert,pos⟩ := List.mem_filter.mp mem
            exact span.empty _ (mem_upperChain.mp vert) (of_decide_eq_true pos)
          exact ⟨(true,z)::rows,.cons ⟨i,j,x,y,span,hd.low,hd.high,nil⟩ al,
            l,congrArg (z :: ·) h⟩

theorem historical_rows (w : Guarded τ S V T H L ss us view l r own)
    (visible : view.old ∈ upperVertices (S ∪ V : Finset Point)) :
    ∃ rows, List.Forall₂ (HistoricalRow τ view L) w.faces.part.live.bands rows ∧
      1 ≤ rows.length ∧ rows.length ≤ 24 ∧
      (∃ pre post, ss = pre ++ (stream false rows ++ post)) ∧
      (∃ pre post, us = pre ++ (stream true rows ++ post)) ∧
      (stream true rows).length = History.reverseCount w.faces.part.live.bands := by
  obtain ⟨a,live,b,eq,_,fw,_⟩ := w.live_rows
  obtain ⟨_,mid,_,_,c,other,d,eq',_,bw,_⟩ := opposite_rows w
  obtain ⟨rows,al,l,h⟩ := weave w.faces.part.live mid fw bw
    (fun _ _ m _ _ x y => reverse_span w visible m x y)
  have len := al.length_eq
  refine ⟨rows,al,len ▸ w.size.1,len ▸ w.size.2,⟨a,b,by rw [l,eq]⟩,⟨c,d,by rw [h,eq']⟩,?_⟩
  have total : (stream false rows).length + (stream true rows).length = rows.length := by
    clear * - rows
    induction rows with
    | nil => rfl
    | cons z tail ih =>
      rcases z with ⟨_|_,z⟩ <;> simp [stream] at ih ⊢ <;> omega
  have count := History.band_count w.faces.part.live
  rw [fw.length_eq] at count
  rw [l] at total
  omega

end DCH.Unified.Merger.PhysMergerStep
