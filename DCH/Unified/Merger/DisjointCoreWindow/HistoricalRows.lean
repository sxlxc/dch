module
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalMerge
public import DCH.Unified.Merger.DisjointCore.Archive
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.History
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp
open scoped Classical

open Overlay Exchange Historical
variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {p q : SiteEnd S T G} {τ : Params} {ss : List SiteData}

/-- The physical descriptors and closed lane interval for an ordinary record. -/
structure Corresponds (τ : Params) (r : Record tab T G) (z : SiteData) : Prop where
  low : z.lo.matches τ false r.lo
  high : z.hi.matches τ true r.hi
  points : z.inner.map (Loc.eval τ) = closedPart (UpperChain S) r.lo.point.1 r.hi.point.1

theorem append_rows {cells : HeldSites tab p q} (al : aligned τ cells ss)
    {rs : List (Record tab T G)} {us : List SiteData}
    (tail : List.Forall₂ (Corresponds τ) rs us) :
    List.Forall₂ (Corresponds τ) (stored cells ++ rs) (ss ++ us) := by
  induction cells generalizing ss with
  | done =>
    change ss = [] at al
    subst ss
    exact tail
  | step cell more ih =>
    cases ss with
    | nil => exact False.elim al
    | cons z zs =>
      obtain ⟨l,h,vals,rest⟩ := al
      refine .cons ⟨l,h,vals.trans ?_⟩ (ih rest)
      cases cell with
      | payload a => exact a.valid.1.points
      | joined _ _ _ _ _ _ rows => exact rows.points

theorem active_rows {rs : List (Record tab T G)}
    (rows : List.Forall₂ (Corresponds τ) rs ss) :
    List.Forall₂ (Corresponds τ) (rs.map Record.active) ss := by
  induction rows with
  | nil => exact .nil
  | cons hd _ ih => exact .cons ⟨hd.low,hd.high,hd.points⟩ ih

private theorem table_eq {L : List Point} (h : L = UpperChain S) :
    storedRows L h = storedRows (UpperChain S) rfl := by subst L; rfl

theorem realize {A B : List Point} (cert : Certified τ A B G ss)
    (other : B = UpperChain B.toFinset) :
    ∃ ps : List (HeldSegment B.toFinset G (storedRows (UpperChain A.toFinset) rfl)),
      ps.map Seeding.columns = realBands (UpperChain A.toFinset) (UpperChain B.toFinset) ∧
      List.Forall₂ (Corresponds τ) (Seeding.records ps) ss := by
  obtain ⟨chain,rest⟩ := cert
  rw [table_eq chain] at rest
  obtain ⟨ps,groups,cols,rfl,rel⟩ := rest
  refine ⟨ps,cols.trans (congrArg₂ realBands chain other),?_⟩
  clear cols
  induction rel with
  | nil => exact .nil
  | cons hd _ ih => exact append_rows hd.1 ih

end DCH.Unified.Merger.DisjointCoreWindow.History
