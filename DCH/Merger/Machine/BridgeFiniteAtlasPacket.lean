module

public import DCH.Merger.Machine.BridgeFinitePhase
public import DCH.Merger.Machine.BridgeSpliceTerminals

/-! Recover the two facing shells and the opposite terminal from the
old represented bridge. Both orientations use the same two atlas entries. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference
open scoped Classical

private theorem incident_sides {I : Inputs} {d g : Bool} {e : Point×Point}
    (mixed : Mixed I.left.toFinset I.right.toFinset e.1 e.2)
    (pivot : EndpointIndex.pivotEnd g e∈(I.side d).toFinset) :
    e.1∈(I.side (firstSide d g)).toFinset ∧ e.2∈(I.side (!(firstSide d g))).toFinset := by
  cases d <;> cases g <;> simp only [EndpointIndex.pivotEnd,firstSide,Bool.not_false,Bool.not_true,ite_true,Inputs.side] at * <;>
    rcases mixed with ⟨a,b,c,f⟩|⟨a,b,c,f⟩ <;> tauto

theorem from_atlas {I : Inputs} {d g : Bool} {p : Point} {L : List Point}
    (ok : I.Legal) (edit : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I)
    {orig xs : Bool→List Cell} (pts : ∀i,(orig i).map Cell.point=I.side i)
    (same : xs (!d)=orig (!d)) {h : Storage} {loc room}
    (atlas : Atlas I orig) (stored : atlas.Stored h loc room) {z : Tagged} (incident : z∈finiteIncident I p g) :
    let e := RequestQueue.partner I z
    ∃a b c,c∈orig (!d) ∧ (if g then a else b)∈orig d ∧
      Nonempty (Resident xs (orig d) d g z.point.1 a b) ∧
      read h (room e.2 false) 1=some (.ptr a.addr) ∧ read h (room e.1 true) 1=some (.ptr b.addr) ∧
      read h (room p g) 2=some (.ptr c.addr) ∧ c.point=EndpointIndex.opposite g e := by
  let e := RequestQueue.partner I z
  let i := firstSide d g
  obtain ⟨seen,finite,_⟩ := Finset.mem_filter.mp incident
  have A : Assigned I z e := RequestQueue.partner_spec ok gp ex seen
  have end_ : EndpointIndex.pivotEnd g e=p := (EndpointIndex.incident_iff ok gp ex seen finite).mp incident
  obtain ⟨l,r⟩ := incident_sides (d:=d) (g:=g) A.2.2 (end_ ▸ List.mem_toFinset.mpr edit.present)
  have lm : e.1∈(orig i).map Cell.point := (pts i).symm ▸ List.mem_toFinset.mp l
  have rm : e.2∈(orig (!i)).map Cell.point := (pts (!i)).symm ▸ List.mem_toFinset.mp r
  obtain ⟨u,mu,up⟩ := List.mem_map.mp lm
  obtain ⟨v,mv,vp⟩ := List.mem_map.mp rm
  obtain ⟨out,ho,oy⟩ := atlas.covers i u mu true e.2 r (up ▸ A.2.2) (up ▸ A.1)
  obtain ⟨inc,hi,ix⟩ := atlas.covers (!i) v mv false e.1 (by simpa using l) (vp ▸ A.2.2) (vp ▸ A.1)
  obtain ⟨_,bM,yM⟩ := atlas.members i u mu true out ho
  obtain ⟨_,aM,xM⟩ := atlas.members (!i) v mv false inc hi
  have IE := (atlas.genuine (!i) v mv false inc hi).event
  have OE := (atlas.genuine i u mu true out ho).event
  change BridgeEvent (I.side (!(!i))).toFinset (I.side (!i)).toFinset inc.contact.point v.point inc.other.point inc.facing.point at IE
  change BridgeEvent (I.side i).toFinset (I.side (!i)).toFinset u.point out.contact.point out.facing.point out.other.point at OE
  have ac : inc.other∈orig i := by simpa using aM
  have res := from_rooms ok gp ex xs orig d g same (fun k => (pts k).trans (ok.side_canonical k)) seen finite (l:=e.1) (r:=e.2) A
    inc.other out.other inc.facing.point out.facing.point l r ac bM (by simpa only [Bool.not_not,ix,vp] using IE) (by simpa only [up,oy] using OE)
  have so := (stored.slots i u mu).used true out ho
  have si := (stored.slots (!i) v mv).used false inc hi
  have left_ : read h (room e.2 false) 1=some (.ptr inc.other.addr) := vp ▸ si.keep
  have right_ : read h (room e.1 true) 1=some (.ptr out.other.addr) := up ▸ so.keep
  cases g
  · have endP : v.point=p := vp.trans end_
    exact ⟨inc.other,out.other,inc.contact,by simpa [i,firstSide] using xM,by simpa [i,firstSide] using bM,res,left_,right_,endP ▸ si.target,ix⟩
  · have endP : u.point=p := up.trans end_
    exact ⟨inc.other,out.other,out.contact,yM,ac,res,left_,right_,endP ▸ so.target,oy⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
