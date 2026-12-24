module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecForward
import Mathlib.Tactic

/-! Deep replacement preserves the two facing tests of every suspended reverse row. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open Set Overlay Historical Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {left right : Point} {view : SpliceView} {own : SpliceView.AnchorOwners view}
  {ss us : List SiteData} {k : Shortcut}
  {q a b : Point} {z : SiteData}


open TwoPhaseEngine
variable {dir : Bool} {a b : SiteEnd V S L} {rows : List (SiteInput T)}
  {A : CandidateTable V} {B : CandidateTable T}
local notation "off" => ReverseWing.Before (l:=left) (r:=right) (d:=dir)

private theorem original_rows {pts : List Point}
    (live : ∀ p ∈ pts, p ∈ upperVertices V) :
    ∃ prior : List (SiteInput V), prior.map SiteInput.p = pts := by
  induction pts with
  | nil => exact ⟨[],rfl⟩
  | cons p ps ih =>
    obtain ⟨a,ha⟩ := ih fun p m => live p (List.mem_cons_of_mem _ m)
    obtain ⟨r⟩ := VertexRays.exists_at (live p List.mem_cons_self)
    exact ⟨⟨p,r⟩::a,by rw [List.map_cons,ha]⟩

theorem wing_guards (w : ReverseWing view V T left right dir)
    (lo : off a.point.1) (hi : off b.point.1)
    (low : z.lo.matches τ false a) (high : z.hi.matches τ true b)
    (inner : z.inner.map (Loc.eval τ) = closedPart (UpperChain V) a.point.1 b.point.1)
    (old : Stamp.Guards τ V S L z) (U : Finset Point) (P : Finset Shortcut) :
    Stamp.Guards τ T U P z := by
  intro join
  obtain ⟨c,tree,tests⟩ := old join
  refine ⟨c,tree,?_⟩
  intro p q first last rows pts
  have l := Border.wing_bound w lo (w.point a lo) low
  have r := Border.wing_bound w hi (w.point b hi) high
  have red : p.redExit = (w.endpoint a lo).redExit := Stamp.same_exit first l
  have blue : q.blueExit = (w.endpoint b hi).blueExit := Stamp.same_exit last r
  rw [red,blue,w.red_exit,w.blue_exit]
  obtain ⟨prior,eq⟩ := original_rows (V:=V) (pts:=z.inner.map (Loc.eval τ)) (by
    rw [inner]
    intro z m
    exact mem_upperChain.mp (List.mem_filter.mp m).1)
  have src := tests a b low high prior eq
  have same (i : ℕ) (at_ : i < rows.length) :
      ∃ h : i < prior.length, (siteRed a.redExit rows[i] → siteRed a.redExit prior[i]) ∧
        (siteBlue b.blueExit rows[i] → siteBlue b.blueExit prior[i]) := by
    have pair := eq.trans pts.symm
    have len := congrArg List.length pair
    simp only [List.length_map] at len
    have h : i < prior.length := by omega
    have pos : prior[i].p = rows[i].p := by
      simpa [List.getElem?_map,at_,h] using congrArg (fun xs => xs[i]?) pair
    have mem := List.mem_map_of_mem (f:=SiteInput.p) (List.getElem_mem h)
    rw [eq,inner] at mem
    have out := w.within lo hi (of_decide_eq_true (List.mem_filter.mp mem).2)
    obtain ⟨f,g⟩ := w.directions prior[i].ray rows[i].ray pos out
    refine ⟨h,?_,?_⟩
    · simp only [siteRed,rightShadowTest,f,pos,imp_self]
    simp only [siteBlue,leftShadowTest,g,pos,imp_self]
  constructor
  · intro i at_ e hit
    obtain ⟨h,t,_⟩ := same i at_
    exact src.1 i h e (t hit)
  intro i at_ e hit
  obtain ⟨h,_,t⟩ := same i at_
  exact src.2 i h e (t hit)

theorem cells_guards (w : ReverseWing view V T left right dir)
    (lo : off a.point.1) (hi : off b.point.1)
    (s : HeldSites A a b)
    (ok : List.Forall₂ (History.Corresponds τ) (stored s) ss)
    (old : ∀ z ∈ ss, Stamp.Guards τ V S L z) :
    ∀ z ∈ ss, ∀ U P, Stamp.Guards τ T U P z := by
  induction s generalizing ss with
  | done => cases ok;simp
  | @step p q r c t ih =>
    cases ok with
    | cons x rest =>
      have mid := w.within lo hi ⟨c.order.1.le,t.order⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact wing_guards w lo mid x.low x.high x.points (old _ List.mem_cons_self)
      exact ih mid hi rest (fun z m => old z (.tail _ m)) z m

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
