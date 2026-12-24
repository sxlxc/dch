module

public import DCH.Merger.Machine.CertificateEventRows

/-! Charge native event-delta extraction to the existing Phase I
potential. Start with the archived sites of an actual legal replacement.
The resident streams passed to the native call contain the old and new
boundary handles, before any duplicate or common events are removed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice Overlay CertificateEventDelta Historical Set
open scoped Classical

theorem band_volume {S T H} (bs : List (SiteBand S T H)) : (columns bs).length≤2*bs.length := by
  induction bs with
  | nil => simp [columns]
  | cons b bs ih =>
    have small : b.handles.length≤2 := by
      cases b with
      | ordinary b =>
        cases b with
        | inverted => simp [SiteBand.handles,Band.endpoints]
        | normal l r => cases l <;> cases r <;> simp [SiteBand.handles,Band.endpoints]
      | reversed a b => cases a <;> cases b <;> simp [SiteBand.handles,ReverseEnd.handles]
    simp only [columns,List.length_map,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

theorem bands_length {S V G} {table : CandidateTable S} {p q : SiteEnd S V G} (s : Sites table p q) :
    s.bands.length=s.cuts.length := by induction s <;> simp_all [Sites.bands,Sites.cuts]

private theorem ordinary {S T G lo hi} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ k∈G, k.Local (upperClosure S) (upperClosure T))
    (span : ∀ x∈Icc lo hi, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x) :
    RoofSite S T (discretize T G) G lo hi := by
  refine RoofSite.of_shortcuts cuts (fun x h => (span x h).2) ?_ ?_
  · intro x h
    obtain ⟨⟨a,ha,ax⟩,b,hb,bx⟩ := (span x h).1
    exact ⟨⟨a,ha,ax.le⟩,b,hb,bx.le⟩
  · intro v hv _
    exact no_partner_boundary gp (upperVertices_subset _ hv) (Finset.disjoint_left.mp dis (upperVertices_subset _ hv))

private theorem inner_prior {T V : Finset Point} (shrunk : upperClosure T⊆upperClosure V) {x}
    (h : InnerSpan (UpperChain T) x) : InnerSpan (UpperChain V) x := by
  obtain ⟨⟨a,ha,ax⟩,b,hb,bx⟩ := h
  obtain ⟨l,hl,le⟩ := (closure_iff_roof.mp (shrunk (mem_upperChain.mp ha).1)).1.1
  obtain ⟨r,hr,ge⟩ := (closure_iff_roof.mp (shrunk (mem_upperChain.mp hb).1)).1.2
  exact ⟨⟨l,hl,le.trans_lt ax⟩,r,hr,bx.trans_le ge⟩

variable {I : Inputs} {dir : Bool} {pivot : Point} {fresh : List Point}
local notation "J" => Inputs.replace I dir pivot fresh
local notation "S" => List.toFinset (Inputs.side I (!dir))
local notation "V" => List.toFinset (Inputs.side I dir)
local notation "T" => List.toFinset (Inputs.side J dir)

/-- The first phase of an ordinary guarded replacement produces its
actual new certificate. From the resident boundaries of that pass one
native call emits the complete old and new event differences. Its steps
are paid together with Phase I by the historical site potential. -/
theorem repair_pass (ok : I.Legal) (legal : LegalReplace I dir pivot fresh)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (J).points)
    (oldDis : Disjoint I.left.toFinset I.right.toFinset) (newDis : Disjoint (J).left.toFinset (J).right.toFinset)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {G : Finset Shortcut} {table : CandidateTable S} {p q : SiteEnd S V G} (sites : Sites table p q)
    (arr : ColumnArray (UpperChain (discretize T G))) (valid : ∀ x∈Icc p.point.1 q.point.1, arr.Valid x)
    (width : p.point.1<q.point.1) (lo : p.point.1≤l.1) (hi : r.1≤q.point.1)
    (cutsOld : ∀ k∈G, k.Local (upperClosure S) (upperClosure V))
    (cutsNew : ∀ k∈G, k.Local (upperClosure S) (upperClosure T))
    (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (old : Finset Point) (cover : sites.Covers old) (csp : ℕ) (toll : ℕ) (large : 41+2*toll≤csp) :
    ∃ (a : Updated T (discretize T G) G p) (F : List (SiteBand S T G)) (pass : Pass (sharpWindows S (discretize T G)) sites a arr F)
      (z : Expenses) (events : List (PhaseEvent S T G)), Account (sharpWindows S (discretize T G)) pass z events ∧
      DispatchLog (sharpWindows S (discretize T G)) p.point.1 q.point.1 events ∧
      SiteBand.Tiling (discretize T G) p.point.1 q.point.1 F ∧
      bandTags p.point.1 q.point.1 sites.bands \ bandTags p.point.1 q.point.1 F = I.eventSet \ (J).eventSet ∧
      bandTags p.point.1 q.point.1 F \ bandTags p.point.1 q.point.1 sites.bands = (J).eventSet \ I.eventSet ∧
      ∀ new_ : Finset Point, PhaseEvent.selections events ⊆ new_ →
        z.rounds+z.saved+z.visits+z.rayWork+toll*F.length ≤
          sites.energy+6*openColumns (UpperChain (discretize T G)) p.point.1 q.point.1+
          (62+7*toll)*sites.cuts.length+intervalWeight S (phaseDrop S V T old new_ csp) p.point.1 q.point.1 := by
  have fixed : ((J).side (!dir)).toFinset=S := by cases dir <;> rfl
  have sideGP (K : Inputs) (gp : GeneralPosition K.points) (dis : Disjoint K.left.toFinset K.right.toFinset) :
      GeneralPosition ((K.side (!dir)).toFinset ∪ (K.side dir).toFinset : Finset Point) ∧
      Disjoint (K.side (!dir)).toFinset (K.side dir).toFinset := by
    cases dir
    · exact ⟨by simpa only [Inputs.points,Inputs.side,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Finset.union_comm] using gp,dis.symm⟩
    · exact ⟨gp,dis⟩
  obtain ⟨oldG,oldD⟩ := sideGP I oldGP oldDis
  obtain ⟨newG,newD⟩ := sideGP J newGP newDis
  rw [fixed] at newG newD
  have domOld (x) (hx : x∈Icc p.point.1 q.point.1) := And.intro (domains x hx).1 (inner_prior legal.shrinking (domains x hx).2)
  have prior := ordinary oldG oldD cutsOld domOld
  have now := ordinary newG newD cutsNew domains
  have shrunk : clippedRegion (upperClosure T) G ⊆ clippedRegion (upperClosure V) G :=
    fun _ m => ⟨legal.shrinking m.1,m.2⟩
  have beyond (x : ℝ) (off : x ∉ Icc p.point.1 q.point.1) : v.Outside x := by
    by_cases first : x<p.point.1
    · exact .inl ⟨l,left,first.trans_le lo⟩
    · exact .inr ⟨r,right,hi.trans_lt (lt_of_not_ge (fun last => off ⟨le_of_not_gt first,last⟩))⟩
  have ends := unchanged_sides dir ok legal.result rfl fixed rfl rfl edit left right (fun x hx => (domains x hx).1) beyond
  obtain ⟨a,F,pass,tile,retired,issued⟩ := from_repair dir ok legal.result oldGP newGP oldDis newDis rfl fixed rfl rfl edit
    left right sites (sharpWindows S (discretize T G)) arr valid width lo hi prior now shrunk cutsOld cutsNew domOld domains
  simp only [ends,Finset.sdiff_self,Finset.union_empty] at retired issued
  obtain ⟨z,events,account,log,paid⟩ := pass.account_with now cutsNew oldG oldD old csp toll large cover
  exact ⟨a,F,pass,z,events,account,log,tile,retired,issued,paid⟩

theorem repaired (ok : I.Legal) (legal : LegalReplace I dir pivot fresh)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (J).points)
    (oldDis : Disjoint I.left.toFinset I.right.toFinset) (newDis : Disjoint (J).left.toFinset (J).right.toFinset)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {G : Finset Shortcut} {table : CandidateTable S} {p q : SiteEnd S V G} (sites : Sites table p q)
    (arr : ColumnArray (UpperChain (discretize T G))) (valid : ∀ x∈Icc p.point.1 q.point.1, arr.Valid x)
    (width : p.point.1<q.point.1) (lo : p.point.1≤l.1) (hi : r.1≤q.point.1)
    (cutsOld : ∀ k∈G, k.Local (upperClosure S) (upperClosure V))
    (cutsNew : ∀ k∈G, k.Local (upperClosure S) (upperClosure T))
    (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (old : Finset Point) (cover : sites.Covers old) (csp : ℕ) (large : 401≤csp) :
    ∃ (a : Updated T (discretize T G) G p) (F : List (SiteBand S T G)) (pass : Pass (sharpWindows S (discretize T G)) sites a arr F)
      (z : Expenses) (events : List (PhaseEvent S T G)), Account (sharpWindows S (discretize T G)) pass z events ∧
      DispatchLog (sharpWindows S (discretize T G)) p.point.1 q.point.1 events ∧
      ∀ (s : Mem) (xs ys : List Row), Resident s.heap sites.bands xs → Resident s.heap F ys →
      s.reg 5=.nil → s.reg 19=.scalar 0 → s.reg 36=Incidence.head xs → s.reg 38=Incidence.head ys →
      ∃ t, Queues s t S xs ys (I.eventSet \ (J).eventSet) ((J).eventSet \ I.eventSet) ∧
      ∀ new_ : Finset Point, PhaseEvent.selections events ⊆ new_ →
        90*(xs.length+ys.length)+23 + z.rounds+z.saved+z.visits+z.rayWork ≤
          sites.energy+6*openColumns (UpperChain (discretize T G)) p.point.1 q.point.1+
          1502*sites.cuts.length+23+intervalWeight S (phaseDrop S V T old new_ csp) p.point.1 q.point.1 := by
  obtain ⟨a,F,pass,z,events,account,log,tile,retired,issued,paid⟩ := repair_pass ok legal oldGP newGP oldDis newDis
    edit left right sites arr valid width lo hi cutsOld cutsNew domains old cover csp 180 large
  refine ⟨a,F,pass,z,events,account,log,?_⟩
  intro s xs ys rx ry nil_ zero current against
  obtain ⟨t,queues⟩ := extract sites.tiling tile s rx ry nil_ zero current against
  refine ⟨t,retired ▸ issued ▸ queues,?_⟩
  intro new_ keep
  have oldSize : xs.length≤2*sites.cuts.length := by
    rw [←bands_length sites];exact rx.volume.trans (band_volume _)
  have newSize : ys.length≤2*F.length := ry.volume.trans (band_volume _)
  have accountCost := paid new_ keep
  omega

end DCH.Merger.Physical.BridgeCode.CertificateDifference
