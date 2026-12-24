module

public import DCH.Merger.Machine.LostEqualityLocalDelta
public import DCH.Merger.Machine.LostEqualityRowTags
public import DCH.Merger.Machine.LostEqualityPatchTags
public import DCH.Merger.Machine.BridgeFiniteEventLists

/-! From a physically marked publication window of an ordinary interior
replacement, execute the full finite equality difference required by the
bridge scheduler. Both label directions use the stationary roof. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical Overlay GuardIndex CertificateEventDelta Set PointerMachine FingerTree.Code SourceSplice BridgeCode
open CertificateDifference (addresses labelled)
open scoped Classical
variable {I : Inputs} {d : Bool} {p : Point} {L : List Point}
local notation "J" => Inputs.replace I d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

theorem addressed_delta (ok : I.Legal) (legal : LegalReplace I d p L)
    (gi : GeneralPosition I.points) (gj : GeneralPosition (J).points)
    (di : Disjoint I.left.toFinset I.right.toFinset) (dj : Disjoint (J).left.toFinset (J).right.toFinset)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {G : Finset Shortcut} {table : CandidateTable S} {a b c e : SiteEnd S V G}
    {whole : Sites table a b} {part : whole.Local c e} {start last : SiteEnd S T G}
    {after_ : Sites table start last} {n} (patch : ArchivePatch part after_ n)
    (first : start.point=a.point) (final_ : last.point=b.point) (width : a.point.1<b.point.1)
    (lo : a.point.1≤l.1) (hi : r.1≤b.point.1)
    (cutsOld : ∀k∈G,k.Local (upperClosure S) (upperClosure V)) (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure T))
    (dom : ∀x∈Icc a.point.1 b.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (s : Mem) (P : Set ℕ) (ends : Point→EndRow) (col : ∀q,(ends q).column=q.1)
    (old new_ : List SiteRow) (oldStop newStop : Word)
    (src : Segment s.heap oldStop old) (mark : Marks s.heap P ends (patch.old.localPart.live.records.map ownerKey) old)
    (dst : Segment s.heap newStop new_) (next : Marks s.heap P ends (patch.window.live.records.map ownerKey) new_)
    (cur : s.reg 52=headTo oldStop old) (stop_ : s.reg 55=oldStop)
    (cur' : s.reg 62=headTo newStop new_) (stop' : s.reg 63=newStop) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    {phaseWork bank limit : ℕ} (budget : PublicationBudget patch.old.localPart.live.records.length patch.window.live.records.length phaseWork bank limit) :
    let work := 139*(old.length+new_.length)+91
    ∃(t : Mem) (lost born : List CertificateDifference.Row),localDelta.Runs s t work (s.size+old.length+new_.length) ∧
      RepairBatch.AddressedDelta I J t lost born (!d) ∧ CertificateDifference.Stream t.heap born ∧
      (∀r∈lost++born,r.1=(ends (atColumn S r.2).point).addr) ∧ t.heap.keys=s.heap.keys ∧
      (∀i f,i∉addresses lost++addresses born ∨ (f≠1 ∧ f≠4) → read t.heap i f=read s.heap i f) ∧
      t.reg 0=s.reg 0 ∧ t.reg 3=s.reg 3 ∧ t.reg 5=.nil ∧ t.reg 19=.scalar 0 ∧ t.reg 49=s.reg 49 ∧
      phaseWork+work+140*bank≤140*limit+27335 ∧ RefsKept s.heap t.heap ∧
      ∀r∈lost++born,r.1∉P ∧ CertificateDifference.Column s.heap r ∧ RefAt s.heap r.1 := by
  let xx := patch.old.localPart.live
  let yy := patch.window.live
  have gx := right_columns xx ends col
  have gy := right_columns yy ends col
  obtain ⟨t,xs,ys,lost,born,run,xval,yval,out⟩ := local_delta s P ends old new_ _ _ oldStop newStop src mark dst next gx gy
    cur stop_ cur' stop' nul zero
  have ox := comparison_order xs _ xval gx
  have oy := comparison_order ys _ yval gy
  obtain ⟨oldTag,oldIds⟩ := values_tags xx ends col xs xval
  obtain ⟨newTag,newIds⟩ := values_tags yy ends col ys yval
  obtain ⟨oldND,ol⟩ := out.retired.labels S ox oy
  obtain ⟨newND,ol'⟩ := out.issued.labels S oy ox
  obtain ⟨away,fresh⟩ := patch_tags ok legal gi gj di dj edit left right patch first final_ width lo hi cutsOld cuts dom
  rw [oldTag,newTag] at ol ol'
  have fixed : ((J).side (!d)).toFinset=S := by cases d <;> rfl
  have ids (xs : List ComparisonRow) : addresses (xs.map ComparisonRow.source)=publicIds xs := by simp [addresses,publicIds,List.map_map,ComparisonRow.source,Function.comp_def]
  have count (k : List SiteKey) (ss : List SiteRow) (rs : List ComparisonRow)
      (mk : Marks s.heap P ends k ss) (eq : rs.map ComparisonRow.source=(k.filterMap (eventValue ends)).reverse) : rs.length≤ss.length := by
    have h := congrArg List.length eq
    simp only [List.length_map,List.length_reverse] at h
    exact h ▸ (List.length_filterMap_le ..).trans_eq mk.length_eq
  have xlen := count _ _ _ mark xval
  have ylen := count _ _ _ next yval
  have cost := budget.withRows 139 139
  have n := mark.length_eq
  have m := next.length_eq
  simp only [List.length_map] at n m
  refine ⟨t,lost.map ComparisonRow.source,born.map ComparisonRow.source,run.mono le_rfl (by omega),⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,
    out.bornStream,?_,out.keys,fun i f h => out.frame i f (by simpa only [ids] using h),out.previous,out.following,out.nil_,out.zero,out.pivot,?_,out.refs,?_⟩
  · simpa only [ids] using out.lostHead
  · simpa only [ids] using out.lostLinks
  · simpa only [ids] using out.bornHead
  · simpa only [ids] using out.bornLinks
  · rw [fixed,public_tags];exact ol.trans away
  · rw [fixed,public_tags];exact ol'.trans fresh
  · rw [fixed,public_tags];exact oldND
  · rw [fixed,public_tags];exact newND
  · intro r m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨v,hit,rfl⟩ := List.mem_map.mp h
      exact oldIds _ (out.retired.subset _ hit)
    · obtain ⟨v,hit,rfl⟩ := List.mem_map.mp h
      exact newIds _ (out.issued.subset _ hit)
  · omega
  · intro r m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨v,hit,rfl⟩ := List.mem_map.mp h
      exact mark.copied xval v (out.retired.subset v hit)
    · obtain ⟨v,hit,rfl⟩ := List.mem_map.mp h
      exact next.copied yval v (out.issued.subset v hit)

end DCH.Merger.Physical.PaperReplace.EqualityIndex
