module

public import DCH.Merger.Machine.LostEqualityRefresh
public import DCH.Merger.Machine.CertificateRepairQueues
public import DCH.Merger.ReestablishMixedCall

/-! Charge the two cache walks to Phase I of the actual replacement.
Each guard can add one reverse margin to a window. The old working
slab contains at most twenty-four cells. New site cells are paid for
by the dispatch that issued the interval's bands. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code BridgeCode LostEquality Historical Set GuardIndex Overlay
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "U" => discretize T G
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G

theorem enlarged_records {a b p q : Old} {all_ : Sites table a b} {s : all_.Local p q} (w : Expanded s) :
    w.localPart.live.records.length≤s.live.cuts.length+2 := by
  have one {c d : Old} (m : Margin c d) : (m.sites table).records.length≤1 := by cases m <;> simp [Margin.sites,Sites.records]
  have l := one w.left
  have r := one w.right
  simp only [Expanded.localPart,Sites.append_records,List.length_append,s.live.record_count];omega

theorem rebuilt_records {a b p q : Old} {all_ : Sites table a b} {s : all_.Local p q} (w : Expanded s)
    {x y : New} (middle : Sites table x y) {F : List (SiteBand S T G)}
    {l : Updated T U G w.low} {u : Updated T U G p} {ue : Updated T U G q} {r : Updated T U G w.high}
    (shape : middle.bands=SiteBand.fuse (w.left.bands l u++F++w.right.bands ue r)) : middle.records.length≤F.length+2 := by
  have one {c d : Old} (m : Margin c d) (l : Updated T U G c) (r : Updated T U G d) : (m.bands l r).length≤1 := by cases m <;> simp [Margin.bands]
  have small := SiteBand.fuse_length (w.left.bands l u++F++w.right.bands ue r)
  rw [middle.record_count,←CertificateDifference.bands_length middle,shape]
  simp only [List.length_append] at small
  have := one w.left l u;have := one w.right ue r;omega

theorem paid_windows {a b p q : Old} {archive : Sites table a b} (s : archive.Local p q) (w : Expanded s)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (lp : Choice false archive.certs archive.equalities l.1 v.old.1 p) (rq : Choice true archive.certs archive.equalities r.1 v.old.1 q)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (shrunk : upperClosure T⊆upperClosure V) (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G)
    (sep : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (archive.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields archive.certs archive.equalities) (forwardZone S V G))
    (oldCuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V)) (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure T))
    (roof : RoofSite S T U G p.point.1 q.point.1) {u arr F} (pass : Pass (sharpWindows S U) s.live u arr F)
    {start stop_ : New} (middle : Sites table start stop_)
    {first : Updated T U G w.low} {last : Updated T U G w.high} {ue : Updated T U G q}
    (shape : middle.bands=SiteBand.fuse (w.left.bands first u++F++w.right.bands ue last))
    (csp : ℕ) (large : 167≤csp) :
    ∃ (z : Expenses) (es : List (PhaseEvent S T G)),Account (sharpWindows S U) pass z es ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
      ∀ marks : Finset Point,PhaseEvent.selections es⊆marks →
      63*(w.localPart.live.records.length+middle.records.length)+13+z.rounds+z.saved+z.visits+z.rayWork ≤
        s.live.energy+36*v.fresh.length+14149+intervalWeight S (phaseDrop S V T archive.selected marks csp) p.point.1 q.point.1 := by
  obtain ⟨oldCount,columns⟩ := Sites.choice_size s edit left right lp rq (Finset.union_comm S V ▸ gp) dis.symm oldCuts shrunk owners owned sep apart spacing
  obtain ⟨z,es,charged,log,paid⟩ := pass.account_with roof cuts gp dis archive.selected csp 63 large s.cover
  refine ⟨z,es,charged,log,fun marks keep => ?_⟩
  have count := enlarged_records w
  have result := rebuilt_records w middle shape
  have bill := paid marks keep
  omega

theorem paid_update {a b p q : Old} {archive : Sites table a b} (s : archive.Local p q) (w : Expanded s)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (lp : Choice false archive.certs archive.equalities l.1 v.old.1 p) (rq : Choice true archive.certs archive.equalities r.1 v.old.1 q)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (shrunk : upperClosure T⊆upperClosure V) (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G)
    (sep : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (archive.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields archive.certs archive.equalities) (forwardZone S V G))
    (oldCuts : ∀k∈G,k.Local (upperClosure S) (upperClosure V)) (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure T))
    (roof : RoofSite S T U G p.point.1 q.point.1) {u arr F} (pass : Pass (sharpWindows S U) s.live u arr F)
    {start stop_ : New} (middle : Sites table start stop_)
    {first : Updated T U G w.low} {last : Updated T U G w.high} {ue : Updated T U G q}
    (shape : middle.bands=SiteBand.fuse (w.left.bands first u++F++w.right.bands ue last))
    (csp toll : ℕ) (large : 41+2*toll≤csp) :
    ∃ (z : Expenses) (es : List (PhaseEvent S T G)),Account (sharpWindows S U) pass z es ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
      ∀ marks : Finset Point,PhaseEvent.selections es⊆marks →
      63*w.localPart.live.records.length+toll*middle.records.length+24+z.rounds+z.saved+z.visits+z.rayWork ≤
        s.live.energy+36*v.fresh.length+3450+170*toll+intervalWeight S (phaseDrop S V T archive.selected marks csp) p.point.1 q.point.1 := by
  obtain ⟨oldCount,columns⟩ := Sites.choice_size s edit left right lp rq (Finset.union_comm S V ▸ gp) dis.symm oldCuts shrunk owners owned sep apart spacing
  obtain ⟨z,es,charged,log,paid⟩ := pass.account_with roof cuts gp dis archive.selected csp toll large s.cover
  refine ⟨z,es,charged,log,fun marks keep => ?_⟩
  have count := enlarged_records w
  have result := rebuilt_records w middle shape
  have bill := paid marks keep
  have cf := Nat.mul_le_mul_left toll result
  have co := Nat.mul_le_mul_left (62+7*toll) oldCount
  simp only [Nat.mul_add,Nat.add_mul] at co cf bill
  omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
