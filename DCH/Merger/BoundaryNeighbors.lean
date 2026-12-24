module

public import DCH.Merger.JoinedBoundary
import Mathlib.Tactic

/-! A positive-width saved reverse streak with an inner source vertex
cannot have an equality-to-equality certificate at its outer boundary.
The adjacent archived cell is bounded by a selected vertex and the lost
equality. Its stored candidate slice is the opening block for Phase II. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
variable {V S : Finset Point} {K : Finset Shortcut} {table : CandidateTable V}
local notation "End" => SiteEnd V S K
local notation "E" => EdgeEquality V S K

theorem Saved.extreme_cells {a b : End} {sites : StoredSites a b} {bs : List (StoredBand V S K)}
    (history : Saved bs sites) :
    a=b ∧ bs=[] ∨
      (∃ c s, StoredBand.normal a c s∈bs ∧ (StoredBand.normal a c s).Valid ∧ c.point.1≤b.point.1) ∧
      (∃ c s, StoredBand.normal c b s∈bs ∧ (StoredBand.normal c b s).Valid ∧ a.point.1≤c.point.1) := by
  induction history with
  | done => exact .inl ⟨rfl,rfl⟩
  | @step p q r bands tail s valid saved ih =>
    right
    have pq := valid.2.1.1
    refine ⟨⟨q,s,List.mem_cons_self,valid,tail.order⟩,?_⟩
    rcases ih with ⟨same,_⟩|⟨_,c,v,last,good,low⟩
    · subst r; exact ⟨p,s,List.mem_cons_self,valid,le_rfl⟩
    · exact ⟨c,v,List.mem_cons_of_mem _ last,good,pq.le.trans low⟩

theorem equalities_empty (a b : E) {s : PayloadState V} (ok : (StoredBand.normal (.equality a) (.equality b) s).Valid)
    {z : Point} (vertex : z∈upperVertices V) (range : z.1∈Icc a.point.1 b.point.1) : False := by
  have hit := ok.1.search_covered ok.2.2.1 ok.2.2.2 ⟨z,(VertexRays.exists_at vertex).some⟩ range
  simp [SiteEnd.redExit,SiteEnd.blueExit,siteRed,siteBlue] at hit

/-- Both ends of a complete reverse streak expose old selected-to-equality
cells. The two selected origins may coincide for a one-selected-point streak. -/
theorem Saved.selected_ends {a b : E} {sites : StoredSites (.equality a) (.equality b)} {bs : List (StoredBand V S K)}
    (history : Saved bs sites) (width : a.point.1<b.point.1)
    (noEq : ∀ e : E, e.point.1∈Ioo a.point.1 b.point.1 → False)
    {z : Point} (vertex : z∈upperVertices V) (range : z.1∈Icc a.point.1 b.point.1)
    (frame : ∀ (p q : End) (s : PayloadState V), StoredBand.normal p q s∈bs → CandidateFrame table p.point q.point s.rows) :
    (∃ (p : PointCertificate V S K) (old : Archived table (.equality a) (.selected p)), StoredBand.normal (.equality a) (.selected p) old.saved∈bs) ∧
    ∃ (q : PointCertificate V S K) (old : Archived table (.selected q) (.equality b)), StoredBand.normal (.selected q) (.equality b) old.saved∈bs := by
  rcases history.extreme_cells with ⟨same,_⟩|⟨⟨p,pre,first,vp,up⟩,⟨q,post,last,vq,low⟩⟩
  · exact (width.ne (congrArg (fun k : End => k.point.1) same)).elim
  constructor
  · cases p with
    | selected p => exact ⟨p,⟨pre,vp,frame _ _ _ first⟩,first⟩
    | equality e =>
      have eq : e.point.1=b.point.1 := up.antisymm (le_of_not_gt (fun lt => noEq e ⟨vp.2.1.1,lt⟩))
      exact (equalities_empty a e vp vertex ⟨range.1,eq ▸ range.2⟩).elim
  · cases q with
    | selected q => exact ⟨q,⟨post,vq,frame _ _ _ last⟩,last⟩
    | equality e =>
      have eq : a.point.1=e.point.1 := low.antisymm (le_of_not_gt (fun lt => noEq e ⟨lt,vq.2.1.1⟩))
      exact (equalities_empty e b vq vertex ⟨eq ▸ range.1,range.2⟩).elim

/-- The exact old payload execution supplies the candidate frames. Its
strict geometric polarity excludes any interior equality record. -/
theorem retained_ends {a b : E} {sites : StoredSites (.equality a) (.equality b)} {bs : List (StoredBand V S K)}
    {old : PayloadState V} {n : ℕ} {w : EdgeWindows V (discretize S K)}
    (run : PayloadRun w (.equality a) (.equality b) old bs n) (history : Saved bs sites)
    (backing : CandidateFrame table a.point b.point old.rows)
    (model : RoofSite V S (discretize S K) K a.point.1 b.point.1)
    (polarity : ∀ x∈Ioo a.point.1 b.point.1, roof (UpperChain V) x<roof (UpperChain (discretize S K)) x)
    {z : Point} (vertex : z∈upperVertices V) (range : z.1∈Ioo a.point.1 b.point.1) :
    (∃ (p : PointCertificate V S K) (old : Archived table (.equality a) (.selected p)), StoredBand.normal (.equality a) (.selected p) old.saved∈bs) ∧
    ∃ (q : PointCertificate V S K) (old : Archived table (.selected q) (.equality b)), StoredBand.normal (.selected q) (.equality b) old.saved∈bs := by
  apply history.selected_ends (range.1.trans range.2) _ vertex (Ioo_subset_Icc_self range)
    (fun p q s mem => (run.archives table backing p q s mem).2)
  intro e inside
  have eq := model.frontier_height e.facing (Ioo_subset_Icc_self inside)
  exact (polarity _ inside).ne (e.height.symm.trans eq)

end DCH.Merger
