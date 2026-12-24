module

public import DCH.Merger.Machine.CertificateBoundaryEdges

/-! Native event queues in the locally repaired slab. Each boundary
occurrence costs one edge test. The historical potential pays the tests
and both difference scans, including repeated occurrences at a shared
endpoint. The bound is independent of the lengths of the source chains. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice Overlay CertificateEventDelta Historical Set
open scoped Classical

def boundaryToll := 2*(produceStep.cost+2+90)

variable {I : Inputs} {dir : Bool} {pivot : Point} {fresh : List Point}
local notation "J" => Inputs.replace I dir pivot fresh
local notation "S" => List.toFinset (Inputs.side I (!dir))
local notation "V" => List.toFinset (Inputs.side I dir)
local notation "T" => List.toFinset (Inputs.side J dir)

theorem repaired_from_edges (ok : I.Legal) (legal : LegalReplace I dir pivot fresh)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (J).points)
    (oldDis : Disjoint I.left.toFinset I.right.toFinset) (newDis : Disjoint (J).left.toFinset (J).right.toFinset)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {G : Finset Shortcut} {table : CandidateTable S} {p q : SiteEnd S V G} (sites : Sites table p q)
    (arr : ColumnArray (UpperChain (discretize T G))) (valid : ∀ x∈Icc p.point.1 q.point.1, arr.Valid x)
    (width : p.point.1<q.point.1) (lo : p.point.1≤l.1) (hi : r.1≤q.point.1)
    (cutsOld : ∀ k∈G, k.Local (upperClosure S) (upperClosure V))
    (cutsNew : ∀ k∈G, k.Local (upperClosure S) (upperClosure T))
    (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (old : Finset Point) (cover : sites.Covers old) (csp : ℕ) (large : 41+2*boundaryToll≤csp) :
    ∃ (a : Updated T (discretize T G) G p) (F : List (SiteBand S T G)) (pass : Pass (sharpWindows S (discretize T G)) sites a arr F)
      (z : Expenses) (events : List (PhaseEvent S T G)), Account (sharpWindows S (discretize T G)) pass z events ∧
      DispatchLog (sharpWindows S (discretize T G)) p.point.1 q.point.1 events ∧
      ∀ (s : Mem) (xs : List Row) (ps : List Proposal), Resident s.heap sites.bands xs →
      List.Forall₂ IncidentEdges (F.flatMap SiteBand.handles) ps.reverse →
      (∀ p∈ps,p.Stored s.heap) → Apart ps → (ps.map Proposal.row).Nodup → Links s.heap 8 (ps.map Proposal.row) .nil →
      (addresses xs).Disjoint (ps.map Proposal.row) → s.reg 36=nextAt (ps.map Proposal.row) .nil → s.reg 38=Incidence.head xs →
      s.reg 5=.nil → s.reg 19=.scalar 0 → s.reg 20=.nil →
      ∃ u t, buildAndExtract.Runs s t ((produceStep.cost+2)*ps.length+90*(xs.length+(produced ps).length)+32) s.size ∧
        Queues u t S xs (produced ps) (I.eventSet \ (J).eventSet) ((J).eventSet \ I.eventSet) ∧
        Clean s u (ps.map Proposal.row) ∧ u.reg 0=s.reg 0 ∧ u.reg 3=s.reg 3 ∧
        ∀ new_ : Finset Point,PhaseEvent.selections events ⊆ new_ →
          (produceStep.cost+2)*ps.length+90*(xs.length+(produced ps).length)+32+z.rounds+z.saved+z.visits+z.rayWork ≤
          sites.energy+6*openColumns (UpperChain (discretize T G)) p.point.1 q.point.1+
          (242+7*boundaryToll)*sites.cuts.length+32+intervalWeight S (phaseDrop S V T old new_ csp) p.point.1 q.point.1 := by
  obtain ⟨a,F,pass,z,events,account,log,tile,retired,issued,paid⟩ := repair_pass ok legal oldGP newGP oldDis newDis
    edit left right sites arr valid width lo hi cutsOld cutsNew domains old cover csp boundaryToll large
  refine ⟨a,F,pass,z,events,account,log,?_⟩
  intro s xs ps prior incidence stored sep ids src away head_ archive nul zero out
  have fixed : ((J).side (!dir)).toFinset=S := by cases dir <;> rfl
  have gp : GeneralPosition (S∪T : Finset Point) := by rw [←fixed,Finset.union_comm,side_union];exact newGP
  have dis : Disjoint S T := by rw [←fixed];cases dir <;> first | exact newDis | exact newDis.symm
  obtain ⟨cols,count,limit⟩ := rows_of_boundaries gp dis cutsNew incidence
  obtain ⟨u,t,run,queues,_,frame,pivot_,right_⟩ := produced_from_stream sites.tiling tile s ps xs prior stored sep ids src away
    (fun stream => Resident.occurrences tile cols stream (produced_addresses ids)) head_ archive nul zero out
  refine ⟨u,t,run,retired ▸ issued ▸ queues,frame,pivot_,right_,?_⟩
  intro new_ keep
  have oldSize : xs.length≤2*sites.cuts.length := by
    rw [←bands_length sites];exact prior.volume.trans (band_volume _)
  have localCost := Nat.mul_le_mul_left (produceStep.cost+2+90) limit
  have pack : (produceStep.cost+2)*ps.length+90*(xs.length+(produced ps).length) ≤
      180*sites.cuts.length+boundaryToll*F.length := by
    rw [count]
    calc
      _ = 90*xs.length+(produceStep.cost+2+90)*ps.length := by ring
      _ ≤ 90*(2*sites.cuts.length)+(produceStep.cost+2+90)*(2*F.length) := Nat.add_le_add (Nat.mul_le_mul_left 90 oldSize) localCost
      _ = _ := by unfold boundaryToll;ring
  have cost := paid new_ keep
  have regroup : (242+7*boundaryToll)*sites.cuts.length=(62+7*boundaryToll)*sites.cuts.length+180*sites.cuts.length := by ring
  rw [regroup]
  omega

end DCH.Merger.Physical.BridgeCode.CertificateDifference
