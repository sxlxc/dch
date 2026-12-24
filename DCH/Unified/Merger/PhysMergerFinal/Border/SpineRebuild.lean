module
public import DCH.Unified.Merger.PhysMergerFinal.Border.RetagColumns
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
open DisjointCoreCreate Relabel Incident
variable {links : Relabel.Links} {high : Bool} {bound_ : BoundRec}

theorem fixed_lane {J B : Inputs} {k : Columns}
    (old : Model τ A I x c) (now : Model τ B J y k) (same : A.side d = B.side d)
    (before : xs ⊆ History.plain x d)
    (after : ∀ z ∈ xs, site links z ∈ History.plain y d) :
    Preserved c k (site links) xs := by
  intro z mz
  have gp : GeneralPosition ((A.side d).toFinset ∪ (A.side (!d)).toFinset : Finset Point) := by
    cases d
    · exact old.pad.general
    rw [Finset.union_comm];exact old.pad.general
  have dis : Disjoint (A.side d).toFinset (A.side (!d)).toFinset := by
    cases d;exact old.pad.apart;exact old.pad.apart.symm
  have gp' : GeneralPosition ((B.side d).toFinset ∪ (B.side (!d)).toFinset : Finset Point) := by
    cases d
    · exact now.pad.general
    rw [Finset.union_comm];exact now.pad.general
  have dis' : Disjoint (B.side d).toFinset (B.side (!d)).toFinset := by
    cases d;exact now.pad.apart;exact now.pad.apart.symm
  have rw_ {X : Data} {Y Z : Inputs} {C : Columns} (m : Model τ Y Z X C) :
      Reflects τ (Y.side d).toFinset (Y.side (!d)).toFinset (X.family τ (!d))
        (History.plain X d) C := by
    cases d;exact m.shape.bounds true;exact m.shape.bounds false
  obtain ⟨p,q,pl,qh⟩ := Pin.matches_of_mem old.cert old.pad.legal (before mz)
  obtain ⟨p',q',pl',qh'⟩ := Pin.matches_of_mem now.cert now.pad.legal (after _ mz)
  obtain ⟨l,r⟩ := rw_ old _ (before mz) _ _ pl qh
  obtain ⟨l',r'⟩ := rw_ now _ (after _ mz) _ _ pl' qh'
  rw [l,r,l',r']
  generalize A.side d = U at gp dis p q pl qh same ⊢
  subst U
  exact ⟨same_coord gp' dis' gp dis pl' (retag_match pl),
    same_coord gp' dis' gp dis qh' (retag_match qh)⟩

theorem rethread {k : Columns} (m : Model τ A I y k)
    (sites : Sites tab p q) (op : Opposite (K:=K) other sites.bands)
    (fw : List.Forall₂ (History.Corresponds τ) (inside sites) sta)
    (bw : List.Forall₂ (History.Corresponds τ) (outside op) edit)
    (woven : Weaves op sta edit rows)
    (first : S = (A.side (!d)).toFinset) (second : T = (A.side d).toFinset)
    (lo : ∀ z ∈ sta, site links z ∈ History.plain y (!d))
    (hi : ∀ z ∈ edit, site links z ∈ History.plain y d) :
    Interval k p.point.1 q.point.1 ((rows.map Prod.snd).map (site links)) := by
  have left : Reflects τ S T H sta (through k links) := by
    rw [first,second]
    have h := reflects_prior (H:=H) m lo
    rwa [Bool.not_not] at h
  have right : Reflects τ T S K edit (through k links) := by
    rw [first,second]
    exact reflects_prior m hi
  exact reindex (g:=site links) (weave_interval sites op (fit_of_rows fw left)
    (fit_of_rows bw right) woven) (fun _ _ => ⟨rfl,rfl⟩)

end Sequence

end DCH.Unified.Merger.PhysMergerFinal.Border
