module
public import DCH.Unified.Merger.DisjointCoreCreate.SpanPlan
public import DCH.Unified.Merger.DisjointCore.ArchiveSpacing
public import DCH.Unified.Merger.DisjointCore.SeedWings
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate.Archive
open DCH.Merger DisjointCore PerturbCmp Overlay Historical Seeding Exchange Filter
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {t : Params} {ss : List SiteData}

private theorem stored_rows {p q : SiteEnd S T G} {cells : HeldSites tab p q}
    (al : aligned t cells ss) :
    List.Forall₂ (fun r z => z.lo.matches t false r.lo) (stored cells) ss := by
  induction cells generalizing ss with
  | done => obtain rfl : ss = [] := al; exact .nil
  | step cell rest ih =>
    cases ss with
    | nil => exact False.elim al
    | cons z zs => exact .cons al.1 (ih al.2.2.2)

private theorem seed_rows {A B : List Point} {ha : A = UpperChain A.toFinset}
    (d : Directional A B ha) (run : d.Runs) (ok : d.Correct) (tiled : Tiled d)
    (rows : List.Forall₂ (Matches t A.toFinset B.toFinset d.out.cuts.toFinset)
      ((realBands A B).flatMap (spans (originColumns d.out.selections))) ss) :
    (names (Seeding.records d.pieces)).image PointCertificate.origin = archiveOrigins t ss := by
  rw [← ok.actual,← run.columns,← run.labels,originColumns,List.map_map] at rows
  obtain ⟨gs,rfl,rel⟩ := groups run.traces tiled rows
  clear rows
  apply names_origins
  generalize d.pieces = ps at rel ⊢
  induction rel with
  | nil => exact .nil
  | cons hd _ ih => exact List.rel_append (stored_rows hd.1) ih

private theorem spaced_plan {A B : List Point} {ha : A = UpperChain A.toFinset}
    (d : Directional A B ha) (run : d.Runs) (ok : d.Correct) (tiled : Tiled d)
    (hb : B = UpperChain B.toFinset)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point))
    (dis : Disjoint A.toFinset B.toFinset) (cross : Crossed A.toFinset B.toFinset)
    (rows : List.Forall₂ (Matches t A.toFinset B.toFinset d.out.cuts.toFinset)
      ((realBands A B).flatMap (spans (originColumns d.out.selections))) ss) :
    ArchiveSpacing t A.toFinset B.toFinset d.out.cuts.toFinset ss := by
  have rev : (Inputs.mk B A).Legal := ⟨hb,ha⟩
  have gp' : GeneralPosition (B.toFinset ∪ A.toFinset : Finset Point) := by rwa [Finset.union_comm]
  obtain ⟨other,back,good⟩ := Seeding.Directional.build rev gp' dis.symm
  have geo : Geometry A.toFinset B.toFinset d.out.cuts.toFinset other.out.cuts.toFinset :=
    ⟨gp,dis,ok.cuts,good.cuts⟩
  obtain ⟨e,f,i,j,w,range,opp⟩ := cross.frame geo
  have cols := run.columns.trans (ok.actual.trans (congrArg₂ realBands ha hb))
  have cols' := back.columns.trans (good.actual.trans (congrArg₂ realBands hb ha))
  obtain ⟨_,_,_,⟨a⟩⟩ := Seeding.prepare run.traces back.traces cols cols'
    (run.four hb gp dis) (back.four ha gp' dis.symm) w range opp
  refine ⟨a.front.certs,a.front.equalities,?_,all_crossings w range a.front,a.initial.forward⟩
  rw [← names_inside,a.retained]
  simpa only [SiteEnd.names,List.toFinset_nil,Finset.union_empty] using seed_rows d run ok tiled rows

theorem seed_spaced {I : Inputs} {x : Data} (legal : I.Legal) (b : Bool)
    (sym : (x.cuts (!b)).map Cut.symbolic = cutPlan I (!b)) :
    ∀ᶠ p in levels, let J := painted p I ∅
      Written p J I b x → ArchiveSpacing p (J.side b).toFinset (J.side (!b)).toFinset
        (x.family p (!b)) ((x.archive b).filter fun s => s.owner.isNone) := by
  filter_upwards [cells_spec legal b,plan legal,seed_crossed legal,TieBookWrapper.padded legal ∅]
    with p rows spec cross pad
  intro J written
  obtain ⟨V,init,eq⟩ := rows
  obtain ⟨ha,d,run,ok,tile,_,family⟩ := spec b
  rw [← sym,List.filterMap_map] at family
  have fam : x.family p (!b) = d.out.cuts.toFinset := family
  have result := run.start
  simp only [initialReal,init,Option.some.injEq] at result
  have sel : d.out.selections = V := congrArg Batch.selections result.symm
  rw [fam]
  refine spaced_plan d run ok tile (pad.legal.side_canonical _) ?_ ?_ ?_ ?_
  · cases b
    · exact pad.general
    rw [Finset.union_comm]; exact pad.general
  · cases b
    · exact pad.apart
    exact pad.apart.symm
  · cases b
    · exact cross.1
    exact cross.2
  rw [sel,← eq,← fam]
  exact written

end DCH.Unified.Merger.DisjointCoreCreate.Archive
