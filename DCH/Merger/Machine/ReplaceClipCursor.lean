module

public import DCH.Merger.Machine.ReplaceClipAndRepair
public import DCH.Merger.OldClipWings
public import DCH.Merger.PacketColumns
import Mathlib.Tactic

/-! Start both repair passes with the old clipped pivot cursor and the
caller packet. The two new search views are represented by local arrays;
their global counterparts are witnesses for the certificate semantics. -/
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

theorem clip_and_repair_from_old (post : SplicePost was s I d pivot L dir lh rh A B es xs slots)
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
    (prior : Cursor (UpperChain (discretize V G)) post.view.old.1) (tab : CandidateTable T) (csp : ℕ) (large : 125≤csp)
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
      let out := ApplyShortcuts.applyAt c L prior.before prior.after l.1 r.1
    ∃ (cursor : Cursor (UpperChain U) post.view.old.1),cursor.before=out.before ∧ cursor.after=out.after ∧
    ∃ (t : Mem) (p q : End) (part : ss.Local p q),withFingers.Runs s t 243 s.size ∧ t.heap=s.heap ∧
      t.reg 60=.ptr (loc p) ∧ t.reg 61=.ptr (loc q) ∧
      (∀ i : Reg,i∉([0,4,56,57,58,59,60,61] : List Reg) → t.reg i=s.reg i) ∧
      let buf := cursor.collect p.point.1 q.point.1
      ∃ (arr : ColumnArray (UpperChain U)) (ord : buf.points.Pairwise fun x y => x.1<y.1) (back : ColumnArray (UpperChain T)) (limit : ℕ),
        arr.keys.size=buf.middle.length ∧
        (∀ x∈Icc p.point.1 q.point.1,(buf.store ord).vertical x=arr.vertical x) ∧
        let reverseView := post.valid.packetArray back
        post.valid.packetColumns.keys.size=post.view.patch.length ∧ reverseView.keys.size=post.view.patch.length ∧
        (∀ i (h : i<post.valid.packetColumns.keys.size) (g : i<reverseView.keys.size),
          post.valid.packetColumns.keys.get ⟨i,h⟩=reverseView.keys.get ⟨i,g⟩) ∧
        (∀ x∈Icc l.1 r.1,post.valid.packetColumns.vertical x=reverseView.vertical x) ∧
        part.Published post.valid legal.shrinking arr (post.valid.packetArray back) tab K csp limit ∧
        out.work+4*post.view.patch.length+applied.visits+243+buf.work+4*buf.points.length+L.length+limit ≤
          ss.energy+253*L.length+10843+3*(∑ z∈S,(phase S V ss.selected z).credit csp) := by
  obtain ⟨c,chain,e⟩ := ApplyShortcuts.cursor_of_view marksBefore post.view (clipping.points.trans post.valid.before.canonical.symm)
  rw [post.fresh] at e
  have edit : (c.view L).Valid V T := e ▸ post.valid
  have rep : ApplyShortcuts.Rep S V G c.chain := chain ▸ clipping
  have at_ : c.center.p.1=post.view.old.1 := congrArg (fun v : SpliceView => v.old.1) e
  let oldFinger : Cursor (UpperChain (discretize V G)) c.center.p.1 :=
    ⟨prior.before,prior.after,prior.repr,fun p m => (prior.lower p m).trans_eq at_.symm,fun p m => at_.trans_lt (prior.upper p m)⟩
  obtain ⟨⟨cur,before,after⟩,cost⟩ := ApplyShortcuts.applyAt_correct c L rep edit legal.shrinking
    (e ▸ left) (e ▸ right) oldFinger
  let cursor : Cursor (UpperChain U) post.view.old.1 :=
    ⟨cur.before,cur.after,cur.repr,fun p m => (cur.lower p m).trans_eq at_,fun p m => at_.symm.trans_lt (cur.upper p m)⟩
  let back := ColumnArray.build (UpperChain T) (upperChain_increasing T)
  obtain ⟨c',chain',e',repped,reg,roof,t,p,q,part,call,heap,lp,rp,keep,arr,sort,limit,sz,vert,run,acc⟩ :=
    clip_and_repair post legal ss loc rows old away inc left right lost_ marksBefore clipping bracket apart spacing
      oldGP oldDis gp dis domains cursor back tab csp large oldCuts E Q spaced revApart marks belongs model
  have roofEq {cc : ApplyShortcuts.Cursor} (shape : cc.view L=post.view) (ch : cc.chain=marksBefore) :
      (ApplyShortcuts.apply cc L).roof=UpperChain (discretize post.view.patch.toFinset G) := by
    have ed : (cc.view L).Valid V T := shape ▸ post.valid
    have rr : ApplyShortcuts.Rep S V G cc.chain := ch ▸ clipping
    have same := ((cc.owners L).array_correct (cc.correct L rr) ed legal.shrinking rr.separate).1
    exact same.trans (congrArg (fun v : SpliceView => UpperChain (discretize v.patch.toFinset G)) shape)
  have same := (roofEq e chain).trans (roofEq e' chain').symm
  have axes : c.center.p.1=c'.center.p.1 := congrArg (fun v : SpliceView => v.old.1) (e.trans e'.symm)
  have co : ApplyShortcuts.applyAt c L prior.before prior.after l.1 r.1=ApplyShortcuts.applyAt c' L prior.before prior.after l.1 r.1 := by
    simp only [ApplyShortcuts.applyAt,same,axes]
  change cur.before=(ApplyShortcuts.applyAt c L prior.before prior.after l.1 r.1).before at before
  change cur.after=(ApplyShortcuts.applyAt c L prior.before prior.after l.1 r.1).after at after
  change (ApplyShortcuts.applyAt c L prior.before prior.after l.1 r.1).work≤_ at cost
  rw [co] at before after cost
  obtain ⟨small,reverseSize,keys,vertical⟩ := post.valid.packet_columns_simulate back left right
  have patch : post.view.patch.length≤L.length+2 := by simpa only [post.fresh] using post.view.patch_length
  exact ⟨c',chain',e',repped,reg,roof,cursor,before,after,t,p,q,part,call,heap,lp,rp,keep,arr,sort,back,limit,
    sz,vert,small,reverseSize,keys,vertical,run,by omega⟩

end DCH.Merger.Physical.PaperReplace.WorkingGuard
