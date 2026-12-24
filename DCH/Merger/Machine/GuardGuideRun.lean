module

public import DCH.Merger.SourceFaceFirst
public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.GuardGuideChoice
import Mathlib.Tactic

/-! Run the two searches on the actual clipped contact strip and the two saved lost-equality words. The bounded interval is a proof witness only. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

variable {p q r : SiteEnd S T G} {part : site.Local p q} {n : Names}
  {g : Bool} {h : ℝ} {fuel : ℕ} {es : List (SiteEnd S T G)}
local notation "End" => SiteEnd S T G

variable {data : Exits}
local notation "holds" => StationLine book (Names.atSite n) (Names.port n)

open Set ClipAccess WorkingGuard
variable {x₀ x₁ mid : ℝ} {low high : Word} {pins : Point → ℕ}
  {ps : List Point} {u m w : Cell} {src : List Cell} {l r' : Point}

variable {guide : Guide} {nameAt : SiteEnd S T G → ℕ}
local notation "ch" g:max h:max e:max => Choice g (Sites.certs site) (Sites.equalities site) h mid e
local notation "saved" g:max h:max val:max => Slot g site (Names.atSite n) h val

variable {old : List CutGuard} {edit : SpliceView} {U : Finset Point}

theorem Guide.Valid.around (ok : guide.Valid site src nameAt)
    (tr : Triple src T u m w) (index : CreateShortcuts.Extents T G old)
    (contact : SourceFace.Covered T G u.point.1 w.point.1)
    (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure T))
    (span_ : ∀x∈Icc a.point.1 b.point.1,InnerSpan (UpperChain S) x)
    (range_ : Icc u.point.1 w.point.1⊆Icc a.point.1 b.point.1)
    (part : site.Local p q) (cap : part.live.records.length≤24)
    (left : Choice false site.certs site.equalities u.point.1 mid p)
    (right : Choice true site.certs site.equalities w.point.1 mid q)
    (ll : Slot false site nameAt u.point.1 low) (rr : Slot true site nameAt w.point.1 high) :
    ∃i j,Choice false site.certs site.equalities u.point.1 mid i ∧
      Choice true site.certs site.equalities w.point.1 mid j ∧
      (guide.read u m w low high).ret=(.ptr (nameAt i),.ptr (nameAt j)) := by
  rw [←ok.names] at ll rr ⊢
  let ps := readThree guide.contacts u m w
  have start (sign : u.point.1∈forwardZone S T G) :
      ∃z,(SourceFace.earliest ps).ret=some z ∧ z.1∈Icc u.point.1 w.point.1 ∧
        ∃e,site.Landing z.1 e ∧ guide.pins z=guide.names.atSite e := by
    have data := tr.contacts index ok.index
    have vert := (source_adjacent tr.points tr.left tr.before).1
    obtain ⟨z,found,vz,pos,zone⟩ := data.first_zone index contact cuts vert sign
      (fun x h => span_ x (range_ h))
    exact ⟨z,found,pos,ok.pinned z vz (range_ pos) zone⟩
  obtain ⟨pin,mem,answer⟩ := anchor_hit part left right ll rr start
  obtain ⟨i,h₁,pos₁⟩ := left_answer ok.line ok.labels part mem cap left ll
  obtain ⟨j,h₂,pos₂⟩ := right_answer ok.line ok.labels part mem cap right rr
  refine ⟨i,j,h₁,h₂,?_⟩
  unfold ps at answer
  simp only [Guide.read,TimeM.ret_bind,TimeM.ret_pure,answer,pos₁,pos₂]

theorem Guide.Valid.select (ok : guide.Valid site src nameAt)
    (tr : Triple src T u m w) (index : CreateShortcuts.Extents T G old)
    (contact : SourceFace.Covered T G u.point.1 w.point.1)
    (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure T))
    (span_ : ∀x∈Icc a.point.1 b.point.1,InnerSpan (UpperChain S) x)
    (change : edit.Valid T U) (l : edit.leftEnd=some u.point) (r : edit.rightEnd=some w.point)
    (shown : edit.old∈upperVertices (S∪T : Finset Point)) (different : edit.old∉S)
    (bracket : a.toRight.1≤u.point.1 ∧ w.point.1≤b.toLeft.1)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (ll : Slot false site nameAt u.point.1 low) (rr : Slot true site nameAt w.point.1 high) :
    ∃i j,Nonempty (site.Local i j) ∧
      Choice false site.certs site.equalities u.point.1 edit.old.1 i ∧
      Choice true site.certs site.equalities w.point.1 edit.old.1 j ∧
      (guide.read u m w low high).ret=(.ptr (nameAt i),.ptr (nameAt j)) := by
  have range_ : Icc u.point.1 w.point.1⊆Icc a.point.1 b.point.1 :=
    Icc_subset_Icc ((owner_before false a).trans bracket.1) (bracket.2.trans (neg_le_neg_iff.mp (owner_before true b)))
  have lt := tr.before.trans tr.after
  obtain ⟨p,q,lp,rq,⟨part⟩⟩ := site.from_exposed change l r shown different cuts
    (range_ ⟨le_rfl,lt.le⟩) (range_ ⟨lt.le,le_rfl⟩)
    ⟨a,List.mem_cons_self,bracket.1⟩ ⟨b,site.last_record,bracket.2⟩
  have cap := part.station_bound change l r lp rq cuts gp dis index.separate
  obtain ⟨i,j,first_,last_,result⟩ := ok.around tr index contact cuts span_ range_ part cap lp rq ll rr
  have low_ : i.point.1<edit.old.1 := first_.bound (change.old_left_link l).2.2.1
  have high_ : edit.old.1<j.point.1 := neg_lt_neg_iff.mp (last_.bound (neg_lt_neg (change.old_right_link r).2.2.1))
  exact ⟨i,j,site.slice ((site.index _).mp first_.record) ((site.index _).mp last_.record)
    (low_.trans high_),first_,last_,result⟩

end Stations

end DCH.Merger.Physical.PaperReplace
