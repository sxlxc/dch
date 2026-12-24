module

public import DCH.Merger.Machine.ReplaceSplicePhases

/-! Feed the ApplyShortcuts result for the actual edited occurrence
into the two repair passes and charge the local mark/roof construction
to the same account. The two untouched lists of marks are persistent. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.WorkingGuard
open Reestablish PointerMachine FingerTree.Code BridgeCode Historical Set Overlay GuardIndex SharedHandle.Creation SharedHandle.Alignment
open scoped Classical



variable {was : Storage} {s : Mem} {I : Inputs} {d : Bool} {pivot : Point} {L : List Point}
  {dir lh rh : ℕ} {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side (Inputs.replace I d pivot L) d)
variable {G K : Finset Shortcut}
local notation "End" => SiteEnd S V G
local notation "U" => discretize T G

theorem clip_and_repair (post : SplicePost was s I d pivot L dir lh rh A B es xs slots)
    (legal : LegalReplace I d pivot L) {table : CandidateTable (I.side (!d)).toFinset} {a b : End} (ss : Sites table a b) (loc : End→ℕ)
    (rows : Bool→List (GuardSeek.Row S V G))
    (old : ∀ g,GuardFingers.Side was g ss.certs ss.equalities (rows g) loc (cells d A B))
    (away : ∀g z,z∈rows g → z.addr∉footprint dir lh rh A B es)
    (inc : ∀g z,z∈(old g).incidences → z.1∉footprint dir lh rh A B es)
    {l r : Point} (left : post.view.leftEnd=some l) (right : post.view.rightEnd=some r)
    (lost_ : ∀g z,Capture.chosen post.view g=some z → Slot g ss loc z.1 (name (slots d pivot g)))
    (marksBefore : List MarkedVertex) (clipping : ApplyShortcuts.Rep S V G marksBefore)
    (bracket : a.toRight.1≤l.1 ∧ r.1≤b.toLeft.1)
    (apart : (ss.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields ss.certs ss.equalities) (forwardZone S V G))
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (domains : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (cursor : Cursor (UpperChain U) post.view.old.1) (back : ColumnArray (UpperChain T)) (tab : CandidateTable T) (csp : ℕ) (large : 125≤csp)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (spaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (revApart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z)
    (model : RoofSite S T U G a.point.1 b.point.1) :
    ∃ c : ApplyShortcuts.Cursor,c.chain=marksBefore ∧ c.view L=post.view ∧
      let applied := ApplyShortcuts.apply c L
      let cuts := SpliceView.retain G applied.discard
      ApplyShortcuts.Rep S T cuts applied.chain ∧
      clippedRegion (upperClosure T) cuts=clippedRegion (upperClosure T) G ∧
      (∀x,Spans post.view.patch x → roof applied.roof x=roof (UpperChain (discretize T cuts)) x) ∧
    ∃ (t : Mem) (p q : End) (part : ss.Local p q),withFingers.Runs s t 243 s.size ∧ t.heap=s.heap ∧
      t.reg 60=.ptr (loc p) ∧ t.reg 61=.ptr (loc q) ∧
      (∀ i : Reg,i∉([0,4,56,57,58,59,60,61] : List Reg) → t.reg i=s.reg i) ∧
      let buf := cursor.collect p.point.1 q.point.1
      ∃ (arr : ColumnArray (UpperChain U)) (ord : buf.points.Pairwise fun x y => x.1<y.1) (limit : ℕ),
        arr.keys.size=buf.middle.length ∧
        (∀ x∈Icc p.point.1 q.point.1,(buf.store ord).vertical x=arr.vertical x) ∧
        part.Published post.valid legal.shrinking arr (post.valid.packetArray back) tab K csp limit ∧
        applied.visits+243+buf.work+4*buf.points.length+L.length+limit ≤
          ss.energy+171*L.length+10627+3*(∑ z∈S,(phase S V ss.selected z).credit csp) := by
  obtain ⟨c,chain,e⟩ := ApplyShortcuts.cursor_of_view marksBefore post.view (clipping.points.trans post.valid.before.canonical.symm)
  rw [post.fresh] at e
  have rep : ApplyShortcuts.Rep S V G c.chain := chain ▸ clipping
  have edit : (c.view L).Valid V T := e ▸ post.valid
  have apply_ := ApplyShortcuts.apply_correct c L rep edit legal.shrinking
  let owners : SpliceView.AnchorOwners post.view := e ▸ c.owners L
  have transport {v w : SpliceView} (id : v=w) (o : SpliceView.AnchorOwners v) (good : o.Correct G) :
      (id ▸ o : SpliceView.AnchorOwners w).Correct G := by cases id;exact good
  have owned : owners.Correct G := transport e _ (c.correct L rep)
  obtain ⟨t,p,q,part,call,heap,pl,qr,keep,arr,ord,limit,size,vertical,run,cost⟩ :=
    splice_phases post legal ss loc rows old away inc left right lost_ clipping.localCut bracket apart spacing
      oldGP oldDis gp dis owners owned clipping.separate domains cursor back tab csp large oldCuts E Q spaced revApart marks belongs model
  have visits := apply_.2.2.2.2.2.1
  exact ⟨c,chain,e,apply_.1,apply_.2.2.1,e ▸ apply_.2.2.2.2.1,t,p,q,part,call,heap,pl,qr,keep,
    arr,ord,limit,size,vertical,run,by omega⟩

end DCH.Merger.Physical.PaperReplace.WorkingGuard
