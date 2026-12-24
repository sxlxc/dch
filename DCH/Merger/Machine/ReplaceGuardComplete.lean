module

public import DCH.Merger.Machine.ReplaceSplicePhases
public import DCH.Merger.Machine.ReplaceInteriorPhases

/-! The guard fingers left by the destructive splice supply both saved
endpoints. Keep their exact addresses and the local array witness together
with the reverse pass, so no full-chain lookup is required by the caller. -/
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

theorem prepare_complete (post : SplicePost was s I d pivot L dir lh rh A B es xs slots)
    (legal : LegalReplace I d pivot L) {table : CandidateTable (I.side (!d)).toFinset} {a b : End} (ss : Sites table a b) (loc : End→ℕ)
    (rows : Bool→List (GuardSeek.Row S V G))
    (old : ∀ g,GuardFingers.Side was g ss.certs ss.equalities (rows g) loc (cells d A B))
    (away : ∀g z,z∈rows g → z.addr∉footprint dir lh rh A B es)
    (inc : ∀g z,z∈(old g).incidences → z.1∉footprint dir lh rh A B es)
    {l r : Point} (left : post.view.leftEnd=some l) (right : post.view.rightEnd=some r)
    (lost_ : ∀g z,Capture.chosen post.view g=some z → Slot g ss loc z.1 (name (slots d pivot g)))
    (cuts : ∀ h∈G,h.Local (upperClosure S) (upperClosure V))
    (bracket : a.toRight.1≤l.1 ∧ r.1≤b.toLeft.1)
    (apart : (ss.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields ss.certs ss.equalities) (forwardZone S V G))
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (owners : SpliceView.AnchorOwners post.view) (owned : owners.Correct G) (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (domains : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (cursor : Cursor (UpperChain U) post.view.old.1) (back : ColumnArray (UpperChain T)) (tab : CandidateTable T) (csp : ℕ) (large : 125≤csp)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    {oldTab : CandidateTable V} (prior : Opposite (K:=K) oldTab ss.bands)
    (spaced : SpliceView.SpacedOn S K (fields prior.selections prior.crossings) (reverseZone S V G))
    (revApart : (prior.selections : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G (fields prior.selections prior.crossings))
    (belongs : ∀ z∈fields prior.selections prior.crossings, z∈MarkerGap.selectedMarkers prior.selections ∨ ∃ e : EdgeEquality S V G, e.point=z)
    (model : RoofSite S T U G a.point.1 b.point.1) :
    ∃ (t : Mem) (p q : End) (part : ss.Local p q),withFingers.Runs s t 243 s.size ∧ t.heap=s.heap ∧
      t.reg 60=.ptr (loc p) ∧ t.reg 61=.ptr (loc q) ∧
      (∀ i : Reg,i∉([0,4,56,57,58,59,60,61] : List Reg) → t.reg i=s.reg i) ∧
      let buf := cursor.collect p.point.1 q.point.1
      ∃ (arr : ColumnArray (UpperChain U)) (ord : buf.points.Pairwise fun x y => x.1<y.1) (limit : ℕ),
        arr.keys.size=buf.middle.length ∧ (∀x∈Icc p.point.1 q.point.1,arr.Valid x) ∧
        (∀ x∈Icc p.point.1 q.point.1,(buf.store ord).vertical x=arr.vertical x) ∧
        Nonempty (FringeInput part prior post.view l r T) ∧
        part.Complete post.view prior arr (post.valid.packetArray back) tab l r csp limit ∧
        231+buf.work+4*buf.points.length+L.length+limit ≤
          ss.energy+prior.energy+(175+3*csp)*L.length+11415+7*(∑ z∈S,(phase S V ss.selected z).credit csp)+(∑ z∈V,(phase V S (prior.selections.image PointCertificate.origin) z).credit csp) := by
  obtain ⟨u,load_,heap,heads,held⟩ := GuardFingers.after_splice post old away inc
  have saved (g : Bool) : u.reg (lost g)=name (slots d pivot g) := by
    cases g
    · exact (held 50 (by decide) (by decide)).trans post.ports.2.2.2.2.1
    · exact (held 51 (by decide) (by decide)).trans post.ports.2.2.2.2.2.1
  have access (g : Bool) (z : Point) (chosen : Capture.chosen post.view g=some z) : Access ss loc u z.1 g := by
    have sl := lost_ g z chosen
    constructor
    · exact saved g ▸ sl
    · intro zone
      obtain ⟨at_,thread,idx⟩ := heads g z chosen
      have no := sl.1 zone
      have empty : (slots d pivot g).isNone := by cases h : slots d pivot g <;> simp_all [name]
      exact ⟨_,at_ empty,thread,idx⟩
  have show_ : post.view.old∈upperVertices (S∪V : Finset Point) := by
    simpa only [Finset.union_comm S V,side_union,post.old] using mem_upperChain.mp legal.exposed
  obtain ⟨t,p,q,part,call,same,pl,qr,keep,arr,ord,limit,sz,valid,vertical,fringe,pub,cost⟩ :=
    complete_phases ss loc u post.valid left right show_ cuts bracket (access false l left) (access true r right)
      ((held 5 (by decide) (by decide)).trans post.ports.2.2.2.2.2.2.2.2.2.1) apart spacing oldGP oldDis gp dis
      legal.shrinking owners owned separate domains cursor back tab csp large oldCuts prior spaced revApart marks belongs model
  have run := Routine.seq_runs 5 load_ call
  have peak : u.size=s.size := congrArg (fun h : Storage => h.keys.card) heap
  refine ⟨t,p,q,part,run.mono le_rfl (by rw [peak,max_self]),same.trans heap,pl,qr,?_,arr,ord,limit,sz,valid,vertical,fringe,pub,?_⟩
  · intro k hk
    exact (keep k (by simp_all)).trans (held k (by simp_all) (by simp_all))
  · simpa only [post.fresh] using cost

end DCH.Merger.Physical.PaperReplace.WorkingGuard
