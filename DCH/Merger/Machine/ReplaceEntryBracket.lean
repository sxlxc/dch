module

public import DCH.Merger.Machine.ReplaceEntryCache
public import DCH.Merger.Machine.ReplaceSlabIndex
public import DCH.Merger.Machine.LostEqualityNext

/-! An interior edit is determined on the old input. Both anchors, the cached choices and the domain of the updated slab follow from that input. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas
local notation "src_" => fun g => SharedHandle.Creation.cells g A B
local notation "foot_" => footprint root l r A B es

variable {ent : BridgeEntry post prior v room}
local notation "domain_" => contactDomain I (J)
local notation "points_" => contactRooms I (J) room
local notation "loc_" => onContacts I (J) p post.loc
local notation "inc_" => onContacts I (J) p (fun x => room x true)
local notation "joint_" => IncidenceSpace post room points_ domain_ loc_ inc_
local notation "layout_" => RetirementLayout post prior room

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G} {whole : Sites table a b}
  {selected : Point→ℕ} {start : ℕ} {priorRows : List SiteRow} {owners : Point→OwnerPair} {faces : Point→EndRow}
local notation "orig_" => guardOf d selected owners
local notation "index_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "registry_" => FaceRegistry post v room dir addr faces G
local notation "marked_" => MarkedSites v.heap faces (publicEvent owners) orig_ whole start priorRows points_ domain_ loc_ inc_ d
local notation "held_" => ArchiveRows was I d root l r A B es prior dir addr G start priorRows selected owners faces
local notation "tag_" => fun g : EdgeEquality S V G => faces (EdgeEquality.point g)
local notation "log_" => logOf tag_ whole
local notation "prevD" => SetLike.coe (Inputs.points I)
local notation "prevP" => (fun q => prior q true) '' prevD
local notation "prior_" => MarkedSites was faces (publicEvent owners) orig_ whole start priorRows
  prevP prevD (locate es) (fun q => prior q true) d

variable {nameAt : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G → ℕ}
  {leftAnchor rightAnchor : Point}
def InteriorDomain (X Y : Finset Point) (l r : Point) :=
  ∀x∈Set.Icc l.1 r.1,InnerSpan (UpperChain X) x ∧ InnerSpan (UpperChain Y) x

local notation "oldDom_" => InteriorDomain S V (SiteEnd.point a) (SiteEnd.point b)
local notation "bracket_" => Bracketed post whole nameAt leftAnchor rightAnchor

structure InteriorEdit (I : Inputs) (d : Bool) (p leftAnchor rightAnchor : Point)
    (G : Finset Shortcut) (a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G) : Prop where
  cut : ∃pre tail,I.side d=pre++p::tail ∧ pre.getLast?=some leftAnchor ∧ tail.head?=some rightAnchor
  bracket : a.toRight.1≤leftAnchor.1 ∧ rightAnchor.1≤b.toLeft.1

local notation "inside_" => InteriorEdit I d p leftAnchor rightAnchor G a b

theorem InteriorEdit.anchors (input : inside_) (ok : I.Legal)
    (post : SplicePost was t I d p L root l r A B es xs slots) :
    post.view.leftEnd=some leftAnchor ∧ post.view.rightEnd=some rightAnchor := by
  obtain ⟨pre,tail,cut,one,two⟩ := input.cut
  have pts := cut.symm.trans (ok.side_canonical d)
  have same : pre++p::tail=(post.view.prefixPart++post.view.leftEnd.toList)++p::(post.view.rightEnd.toList++post.view.suffixPart) := by
    simpa only [SpliceView.oldList,post.old,List.append_assoc,List.cons_append,List.nil_append]
      using pts.trans post.valid.before.canonical.symm
  have increasing := upperChain_increasing V
  rw [←pts] at increasing
  obtain ⟨_,aft,bef⟩ := List.pairwise_append.mp increasing
  have outA : p∉pre := fun m => (bef _ m _ List.mem_cons_self).false
  have outB : p∉tail := fun m => ((List.pairwise_cons.mp aft).1 _ m).false
  obtain ⟨before,_,after_⟩ := (List.append_cons_inj_of_notMem outA outB).mp same
  constructor
  · rw [←one,before]
    cases eq : post.view.leftEnd <;> simp [post.valid.left,eq]
  · rw [←two,after_]
    cases eq : post.view.rightEnd <;> simp [post.valid.right,eq]

theorem inner_after {U W : Finset Point} {view : SpliceView} (valid : view.Valid U W)
    {lo hi : Point} (left : view.leftEnd=some lo) (right : view.rightEnd=some hi)
    {x} (old : InnerSpan (UpperChain U) x) : InnerSpan (UpperChain W) x := by
  have keep (q : Point) (m : q∈UpperChain U) (ne : q≠view.old) : q∈UpperChain W := by
    rw [←valid.before.canonical] at m
    rw [←valid.after.canonical]
    simp only [SpliceView.oldList,SpliceView.newList,List.mem_append,List.mem_singleton] at m ⊢
    tauto
  have low : lo∈UpperChain W := by rw [←valid.after.canonical];simp [SpliceView.newList,left]
  have high : hi∈UpperChain W := by rw [←valid.after.canonical];simp [SpliceView.newList,right]
  obtain ⟨⟨z,m,i⟩,w,n,j⟩ := old
  constructor
  · by_cases h : z=view.old
    · subst z;exact ⟨lo,low,(valid.old_left_link left).2.2.1.trans i⟩
    · exact ⟨z,keep z m h,i⟩
  · by_cases h : w=view.old
    · subst w;exact ⟨hi,high,j.trans (valid.old_right_link right).2.2.1⟩
    · exact ⟨w,keep w n h,j⟩

theorem InteriorEdit.bracketed (input : inside_) (rep : before_) (legal : LegalReplace I d p L)
    (post : SplicePost was t I d p L root l r A B es xs slots)
    (ex : exclusive I) (rows : held_) (priorSites : prior_)
    (eqs : EqualityFields was prior slots src_) (identity : ∀g,nameAt (.equality g)=(faces g.point).addr)
    (cuts : ∀g∈G,g.Local (upperClosure S) (upperClosure V)) (dom : oldDom_) :
    Bracketed post whole nameAt leftAnchor rightAnchor := by
  obtain ⟨_,tab⟩ := rep.ready
  obtain ⟨left,right⟩ := input.anchors tab.legal post
  refine ⟨left,right,?_,input.bracket,fun x m => ⟨(dom _ m).1,inner_after post.valid left right (dom _ m).2⟩⟩
  have cache : EqualityIndex.Cache was {q | q∈(A++B).map Cell.point} (fun q => prior q true) d log_ :=
    fun x m => priorSites.resident.incidence x (rep.coordinates.mp m)
  have dis : Disjoint S V := by cases d;exact ex.symm;exact ex
  exact post.indexed_slots legal whole tag_ nameAt rows.edges identity eqs cache left right cuts input.bracket dis

end DCH.Merger.Physical.PaperReplace
