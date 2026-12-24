module

public import DCH.Merger.ReestablishArchive
public import DCH.Merger.ReestablishBuffer
public import DCH.Merger.ExposedPatch
import Mathlib.Tactic

/-! Start both passes at a single packet incidence and a represented
certificate. The temporary arrays are paid with the packet, independent
of the number of points in either full chain. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex Reestablish
open scoped Classical
variable {S T V : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "U" => discretize T G

theorem Sites.last_record {a b : Old} (s : Sites table a b) : b∈a::s.records := by
  induction s with
  | done => exact .head _
  | step _ _ ih => exact .tail _ ih

def Sites.Local.PacketRun {a b p q : Old} {all : Sites table a b} (s : all.Local p q) (v : SpliceView)
    (edit : v.Valid V T) (cursor : Cursor (UpperChain U) v.old.1) (back : ColumnArray (UpperChain T))
    (tab : CandidateTable T) (K : Finset Shortcut) (csp : ℕ) : Prop :=
      let b := cursor.collect p.point.1 q.point.1
      ∃ (arr : ColumnArray (UpperChain U)) (sort : b.points.Pairwise fun p q => p.1<q.1) (limit : ℕ),
        arr.keys.size=b.middle.length ∧
        (∀ x∈Icc p.point.1 q.point.1, (b.store sort).vertical x=arr.vertical x) ∧
        Sites.Repaired s arr (edit.packetArray back) tab K csp limit ∧
        b.work+4*b.points.length+v.fresh.length+limit ≤
          all.energy+156*v.fresh.length+10350+3*(∑ z∈S, (phase S V all.selected z).credit csp)

theorem Sites.Local.aligned_run {a b p q : Old} {all : Sites table a b} (s : all.Local p q) {v : SpliceView} (edit : v.Valid V T)
    {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (hp : Choice false all.certs all.equalities l.1 v.old.1 p) (hq : Choice true all.certs all.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (shrunk : upperClosure T⊆upperClosure V)
    (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G) (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields all.certs all.equalities) (forwardZone S V G))
    (domains : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (cursor : Cursor (UpperChain U) v.old.1) (back : ColumnArray (UpperChain T)) (tab : CandidateTable T) (csp : ℕ) (large : 125≤csp)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (spaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (revApart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z) :

      let b := cursor.collect p.point.1 q.point.1
      ∃ (arr : ColumnArray (UpperChain U)) (sort : b.points.Pairwise fun p q => p.1<q.1) (limit : ℕ),
        arr.keys.size=b.middle.length ∧ (∀x∈Icc p.point.1 q.point.1,arr.Valid x) ∧
        (∀ x∈Icc p.point.1 q.point.1, (b.store sort).vertical x=arr.vertical x) ∧
        Sites.Repaired s arr (edit.packetArray back) tab K csp limit ∧
        b.work+4*b.points.length+v.fresh.length+limit ≤
          all.energy+156*v.fresh.length+10350+3*(∑ z∈S, (phase S V all.selected z).credit csp) := by
  have lv := (edit.old_left_link left).2.2.1
  have rv := (edit.old_right_link right).2.2.1
  have center : v.old.1∈Icc p.point.1 q.point.1 := And.intro (hp.bound lv).le (neg_lt_neg_iff.mp (hq.bound (neg_lt_neg rv))).le
  obtain ⟨arr,sort,sz,_,scan,rows,valid,heights,_⟩ := cursor.arrays center (ColumnArray.build _ (upperChain_increasing U))
  have dom (x) (h : x∈Icc p.point.1 q.point.1) := domains x ⟨s.before.order.trans h.1,h.2.trans s.after.order⟩
  have run := Sites.twoPhases_at s edit left right hp hq oldGP oldDis gp dis formerCuts shrunk owners owned separate apart spacing
    dom arr (fun x h => (valid x h).1) csp large oldCuts (edit.packetArray back) (fun _ _ h => edit.packetArray_valid back left right h)
    tab E Q spaced revApart marks belongs
  obtain ⟨_,count⟩ := Sites.choice_size s edit left right hp hq (Finset.union_comm S V ▸ oldGP) oldDis.symm formerCuts shrunk owners owned separate apart spacing
  refine ⟨arr,sort,_,sz,fun _ h => (valid _ h).1,?_,run,?_⟩
  · intro x h
    obtain ⟨_,⟨⟨l,hl,lx⟩,r,hr,rx⟩⟩ := dom x h
    exact heights x h ((discretize_span _).mpr ⟨⟨l,hl,lx.le⟩,r,hr,rx.le⟩)
  · let b := cursor.collect p.point.1 q.point.1
    have len : b.points.length≤b.middle.length+2 := by
      unfold Buffer.points
      cases b.previous <;> cases b.following <;> simp
    change arr.keys.size=b.middle.length at sz
    have rev := edit.packetArray_cost back
    have fwd : SplitArray.potential arr.keys.size≤3*b.middle.length := by rw [sz,SplitArray.potential]; omega
    change b.work+4*b.points.length+v.fresh.length+(_+_+_+_+_+_)≤_
    change b.work≤5*b.middle.length+7 at scan
    change b.middle.length≤openColumns (UpperChain U) p.point.1 q.point.1+2 at rows
    omega


theorem Sites.Local.packet_run {a b p q : Old} {all : Sites table a b} (s : all.Local p q) {v : SpliceView} (edit : v.Valid V T)
    {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (hp : Choice false all.certs all.equalities l.1 v.old.1 p) (hq : Choice true all.certs all.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (shrunk : upperClosure T⊆upperClosure V)
    (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G) (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields all.certs all.equalities) (forwardZone S V G))
    (domains : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (cursor : Cursor (UpperChain U) v.old.1) (back : ColumnArray (UpperChain T)) (tab : CandidateTable T) (csp : ℕ) (large : 125≤csp)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (spaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (revApart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z) :
    s.PacketRun v edit cursor back tab K csp := by
  obtain ⟨arr,sort,limit,sz,_,eq,phases,bill⟩ :=
    s.aligned_run edit left right hp hq oldGP oldDis gp dis formerCuts shrunk owners owned separate apart spacing
      domains cursor back tab csp large oldCuts E Q spaced revApart marks belongs
  exact ⟨arr,sort,limit,sz,eq,phases,bill⟩

/-- All geometric data here concern the represented old certificate or
the legal edit. Neither new guards nor new crossing or selected lists
are among the parameters. -/
theorem Sites.packet_repair {a b : Old} (all : Sites table a b) {v : SpliceView} (edit : v.Valid V T)
    {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (shown : v.old∈upperVertices (S∪V : Finset Point)) (different : v.old∉S)
    (bracket : a.toRight.1≤l.1 ∧ r.1≤b.toLeft.1)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (shrunk : upperClosure T⊆upperClosure V)
    (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G) (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields all.certs all.equalities) (forwardZone S V G))
    (domains : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (cursor : Cursor (UpperChain U) v.old.1) (back : ColumnArray (UpperChain T)) (tab : CandidateTable T) (csp : ℕ) (large : 125≤csp)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (spaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (revApart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z) :
    ∃ (p q : Old) (s : all.Local p q), Choice false all.certs all.equalities l.1 v.old.1 p ∧
      Choice true all.certs all.equalities r.1 v.old.1 q ∧
      let b := cursor.collect p.point.1 q.point.1
      ∃ (arr : ColumnArray (UpperChain U)) (sort : b.points.Pairwise fun p q => p.1<q.1) (limit : ℕ),
        arr.keys.size=b.middle.length ∧
        (∀ x∈Icc p.point.1 q.point.1, (b.store sort).vertical x=arr.vertical x) ∧
        Sites.Repaired s arr (edit.packetArray back) tab K csp limit ∧
        b.work+4*b.points.length+v.fresh.length+limit ≤
          all.energy+156*v.fresh.length+10350+3*(∑ z∈S, (phase S V all.selected z).credit csp) := by
  have le := (owner_before false a).trans bracket.1
  have ge := bracket.2.trans (neg_le_neg_iff.mp (owner_before true b))
  have lv := (edit.old_left_link left).2.2.1
  have rv := (edit.old_right_link right).2.2.1
  have lr := lv.trans rv
  obtain ⟨p,q,hp,hq,⟨s⟩⟩ := all.from_exposed edit left right shown different formerCuts ⟨le,lr.le.trans ge⟩
    ⟨le.trans lr.le,ge⟩ ⟨a,List.mem_cons_self,bracket.1⟩ ⟨b,all.last_record,bracket.2⟩
  exact ⟨p,q,s,hp,hq,s.packet_run edit left right hp hq oldGP oldDis gp dis formerCuts shrunk owners owned separate apart spacing domains cursor back tab csp large oldCuts E Q spaced revApart marks belongs⟩

end DCH.Merger.Historical
