module
public import DCH.Unified.Merger.TwoPhaseEngine.ForestCertificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open DCH.Merger OracleArray Overlay Set
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
local notation "End" => SiteEnd S T H
local notation "Cert" => PointCertificate S T H
local notation "Ev" => PhaseEvent S T H


open DisjointCore DisjointCoreTwoPhase PerturbCmp
namespace Second
variable {tab : CandidateTable S} {blocks : List (HeldSegment T H tab)}
  {ys : List SiteData} {b : Bool} {τ : Params}

theorem frames (models : blocks.Forall₂ (CandidateModels b τ) ys)
    (roof : ∀ j ∈ jobs blocks ys, j.a.Ordered j.d ∧
      RoofSite S T U H j.a.point.1 j.d.point.1 ∧ Refine.Above U j) :
    ((jobs blocks ys).map Refine.Job.columns).reverse = blocks.map Seeding.columns ∧
      ∀ j ∈ jobs blocks ys, Refine.Framed tab U j := by
  simp only [jobs,List.map_reverse,List.reverse_reverse,List.mem_reverse] at roof ⊢
  induction models with
  | nil => simp
  | @cons a z tail rest _ _ ih =>
    rw [List.zipWith_cons_cons] at roof
    obtain ⟨cols,good⟩ := ih (fun _ m => roof _ (.tail _ m))
    rw [List.zipWith_cons_cons,List.map_cons,cols,List.map_cons]
    refine ⟨rfl,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|hm
    · obtain ⟨width,model,_⟩ := roof _ List.mem_cons_self
      exact ⟨⟨a.a,a.b,rfl,rfl⟩,CandidateFrame.start tab _ a.a.point a.b.point width.1.le
        (ColumnArray.valid_build (upperChain_increasing S) _) (ColumnArray.valid_build _ _),model⟩
    exact good j hm

def Segments (τ : Params) (U : Finset Point) (blocks : List (HeldSegment T H tab))
    (edit : List SiteData) :=
  ∃ (pieces : List (HeldSegment T H tab)) (groups : List (List SiteData)),
    pieces.map Seeding.columns = blocks.map Seeding.columns ∧ groups.flatten = edit ∧
    pieces.Forall₂ (fun z rows => aligned τ z.cells rows ∧
      SiteBand.Tiling U z.a.point.1 z.b.point.1 (cellBands z.cells) ∧ ReverseRows rows false) groups

theorem segments {edit events} (models : blocks.Forall₂ (CandidateModels b τ) ys)
    (forest : Refine.Forest W τ (jobs blocks ys) edit events) :
    Segments τ U blocks edit := by
  obtain ⟨cols,framed⟩ := frames models forest.valid
  obtain ⟨pieces,groups,eq,flat,aligned⟩ := forest.groups framed
  exact ⟨pieces,groups,eq.trans cols,flat,aligned⟩

/-- A sublist only certifies its own columns. For a full pass the
additional column identity is exactly the one required by Certified. -/
theorem certified {A B : List Point} (chain : A = UpperChain A.toFinset)
    {bs : List (HeldSegment B.toFinset H (storedRows A chain))}
    {w : EdgeWindows A.toFinset (discretize B.toFinset H)} {edit events}
    (models : bs.Forall₂ (CandidateModels b τ) ys)
    (forest : Refine.Forest w τ (jobs bs ys) edit events)
    (columns : bs.map Seeding.columns = realBands A B) : Certified τ A B H edit := by
  obtain ⟨cols,framed⟩ := frames models forest.valid
  exact forest.certified chain framed (cols.trans columns)

end Second

end DCH.Unified.Merger.TwoPhaseEngine
