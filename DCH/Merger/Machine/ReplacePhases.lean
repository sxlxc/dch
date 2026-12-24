module

public import DCH.Merger.Machine.ReplaceWorkingSlab
public import DCH.Merger.ReestablishMixedCall

/-! Execute both saved guard lookups, use their returned endpoints to
run both phases, then reattach the unchanged parts of the forward
archive. The published energy belongs to the same repair run. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.WorkingGuard
open Reestablish
open PointerMachine FingerTree.Code BridgeCode Historical Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "U" => discretize T G

theorem phases {a b : End} (ss : Sites table a b) (loc : End→ℕ) (s : Mem)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (shown : v.old∈upperVertices (S∪V : Finset Point)) (cuts : ∀ h∈G,h.Local (upperClosure S) (upperClosure V))
    (bracket : a.toRight.1≤l.1 ∧ r.1≤b.toLeft.1) (left_ : Access ss loc s l.1 false) (right_ : Access ss loc s r.1 true)
    (nul : s.reg 5=.nil) (apart : (ss.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields ss.certs ss.equalities) (forwardZone S V G))
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (shrunk : upperClosure T⊆upperClosure V)
    (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G) (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (domains : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (cursor : Cursor (UpperChain U) v.old.1) (back : ColumnArray (UpperChain T)) (tab : CandidateTable T) (csp : ℕ) (large : 125≤csp)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (spaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (revApart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z)
    (model : RoofSite S T U G a.point.1 b.point.1) :
    ∃ (t : Mem) (p q : End) (part : ss.Local p q),choosePair.Runs s t 231 s.size ∧ t.heap=s.heap ∧
      t.reg 60=.ptr (loc p) ∧ t.reg 61=.ptr (loc q) ∧
      (∀ i : Reg,i∉([0,4,58,59,60,61] : List Reg) → t.reg i=s.reg i) ∧
      let buf := cursor.collect p.point.1 q.point.1
      ∃ (arr : ColumnArray (UpperChain U)) (ord : buf.points.Pairwise fun x y => x.1<y.1) (limit : ℕ),
        arr.keys.size=buf.middle.length ∧
        (∀ x∈Icc p.point.1 q.point.1,(buf.store ord).vertical x=arr.vertical x) ∧
        part.Published edit shrunk arr (edit.packetArray back) tab K csp limit ∧
        231+buf.work+4*buf.points.length+v.fresh.length+limit ≤
          ss.energy+156*v.fresh.length+10581+3*(∑ z∈S,(phase S V ss.selected z).credit csp) := by
  have member := (edit.before.inputs v.old).mp (by simp [SpliceView.oldList])
  have different : v.old∉S := fun h => Finset.disjoint_left.mp oldDis h member
  obtain ⟨t,p,q,part,run,heap,lp,rq,keep,hp,hq,_⟩ :=
    pair_runs ss loc s edit left right shown different cuts bracket left_ right_ nul apart spacing
  obtain ⟨arr,sort,limit,size,vertical,repair,cost⟩ := part.packet_run edit left right hp hq oldGP oldDis gp dis cuts shrunk owners owned separate
    apart spacing domains cursor back tab csp large oldCuts E Q spaced revApart marks belongs
  exact ⟨t,p,q,part,run,heap,lp,rq,keep,arr,sort,limit,size,vertical,
    repair.publish_mixed edit left right oldGP oldDis shrunk apart ((owner_before false a).trans bracket.1)
      (bracket.2.trans (neg_le_neg_iff.mp (owner_before true b))) hp hq model,by omega⟩

end DCH.Merger.Physical.PaperReplace.WorkingGuard
