module

public import DCH.Merger.Machine.ClippedResident
import Mathlib.Tactic

/-! Run the native working-guard and old clipped-finger lookups from
the staged paper entry. The old cursor and both updated local arrays
are recovered from the represented heap and the guarded replacement. -/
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

def withClippedFinger (d : Bool) : Routine R F := .seq 5 withFingers ((ClippedLookup.lookup d).code 5)

theorem clip_and_repair_from_index (post : SplicePost was s I d pivot L dir lh rh A B es xs slots)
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
    (index : ClippedLookup.Resident was d V G marksBefore (locate es) (footprint dir lh rh A B es)) (tab : CandidateTable T) (csp : ℕ) (large : 125≤csp)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (spaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (revApart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z)
    (model : RoofSite S T U G a.point.1 b.point.1) :
    ∃ prior : Cursor (UpperChain (discretize V G)) post.view.old.1,
    ∃ c : ApplyShortcuts.Cursor,c.chain=marksBefore ∧ c.view L=post.view ∧
      let applied := ApplyShortcuts.apply c L
      let cuts := SpliceView.retain G applied.discard
      ApplyShortcuts.Rep S T cuts applied.chain ∧
      clippedRegion (upperClosure T) cuts=clippedRegion (upperClosure T) G ∧
      (∀x,Spans post.view.patch x → roof applied.roof x=roof (UpperChain (discretize T cuts)) x) ∧
      let out := ApplyShortcuts.applyAt c L prior.before prior.after l.1 r.1
    ∃ (cursor : Cursor (UpperChain U) post.view.old.1),cursor.before=out.before ∧ cursor.after=out.after ∧
    ∃ (t : Mem) (p q : End) (part : ss.Local p q),(withClippedFinger d).Runs s t 263 s.size ∧ t.heap=s.heap ∧
      t.reg 60=.ptr (loc p) ∧ t.reg 61=.ptr (loc q) ∧
      t.reg 173=name (prior.before.map index.loc).head? ∧ t.reg 174=name (prior.after.map index.loc).head? ∧
      SourceSplice.Links t.heap 1 (prior.before.map index.loc) .nil ∧ SourceSplice.Links t.heap 6 (prior.after.map index.loc) .nil ∧
      (∀ i : Reg,i.val<170 → i∉([0,4,56,57,58,59,60,61] : List Reg) → t.reg i=s.reg i) ∧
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
        out.work+4*post.view.patch.length+applied.visits+263+buf.work+4*buf.points.length+L.length+limit ≤
          ss.energy+253*L.length+10863+3*(∑ z∈S,(phase S V ss.selected z).credit csp) := by
  obtain ⟨c,chain,e⟩ := ApplyShortcuts.cursor_of_view marksBefore post.view (clipping.points.trans post.valid.before.canonical.symm)
  rw [post.fresh] at e
  have vertex : c.center∈marksBefore := chain ▸ (show c.center∈c.chain by simp [ApplyShortcuts.Cursor.chain])
  have at_ : c.center.p=post.view.old := congrArg SpliceView.old e
  have orig : c.center.p=pivot := at_.trans post.old
  have ctr : c.center.p∈upperVertices V := mem_upperChain.mp (clipping.points ▸ List.mem_map_of_mem vertex)
  obtain ⟨raw,_⟩ := (ApplyShortcuts.predecessorOf_correct c.center ctr (clipping.owners _ vertex) clipping.separate
    index.index index.get index.handles).cursor
  let prior : Cursor (UpperChain (discretize V G)) post.view.old.1 := ⟨raw.before,raw.after,raw.repr,
    fun p m => (raw.lower p m).trans_eq (congrArg Prod.fst at_),fun p m => (congrArg Prod.fst at_).symm.trans_lt (raw.upper p m)⟩
  obtain ⟨c',parts,view',rep,region,roof,cursor,before,after,t,p,q,part,run,heap,preg,qreg,frame,arr,ord,back,limit,
    sz,vertical,ak,bk,keys,values,published,charged⟩ := clip_and_repair_from_old post legal ss loc rows old away inc
      left right lost_ marksBefore clipping bracket apart spacing oldGP oldDis gp dis domains prior tab csp large oldCuts
      E Q spaced revApart marks belongs model
  have zero : t.reg 5=.nil := (frame 5 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.2.1
  obtain ⟨u,seen,lookup_,replaced,front,back_,leftward,rightward,stable⟩ := ClippedLookup.from_room post t heap
    (frame 49 (by decide)) zero clipping index c.center vertex orig
  obtain rfl := ApplyShortcuts.cursor_unique raw seen
  have combined := Routine.seq_runs 5 run lookup_
  have size : t.size=s.size := congrArg Finset.card (congrArg Finmap.keys heap)
  refine ⟨prior,c',parts,view',rep,region,roof,cursor,before,after,u,p,q,part,combined.mono (by decide) (by simp [size]),
    replaced.trans heap,(stable _ (by decide)).trans preg,(stable _ (by decide)).trans qreg,front,back_,leftward,rightward,
    fun i hi hin => (stable i hi).trans (frame i hin),arr,ord,back,limit,sz,vertical,ak,bk,keys,values,published,?_⟩
  omega

end DCH.Merger.Physical.PaperReplace.WorkingGuard
