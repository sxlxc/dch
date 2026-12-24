module

public import DCH.Merger.SourceFaceFirst
public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.GuardGuide
import Mathlib.Tactic

/-! The station pointer chosen from the slots belongs to the repair interval. The returned addresses satisfy the phase choices, including the cases with one or two lost crossings. -/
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
local notation "at_" => Names.atSite n
local notation "ch" g:max h:max e:max => Choice g (Sites.certs site) (Sites.equalities site) h mid e
local notation "saved" g:max h:max val:max => Slot g site (Names.atSite n) h val

theorem anchor_hit (part : site.Local p q)
    (lp : ch false x₀ p) (rq : ch true x₁ q)
    (lhs : saved false x₀ low) (rhs : saved true x₁ high)
    (contact : x₀∈forwardZone S T G → ∃z,(SourceFace.earliest ps).ret=some z ∧
        z.1∈Icc x₀ x₁ ∧ ∃e,site.Landing z.1 e ∧ pins z=n.atSite e) :
    ∃e∈p::part.live.records,(anchor pins ps low high).ret=n.atSite e := by
  cases lp with
  | inside e _ _ near neg =>
    exact ⟨_,List.mem_cons_self,by simp [anchor,lhs.2 e neg near]⟩
  | outside left sign =>
    cases rq with
    | inside e _ _ near neg =>
      exact ⟨_,part.live.last_record,by simp [anchor,lhs.1 sign,rhs.2 e neg near]⟩
    | outside right up =>
      obtain ⟨z,got,pos,e,land,id_⟩ := contact sign
      have hit : e∈p::part.live.records :=
        land.between (l:=(x₀,0)) (r':=(x₁,0)) part left right pos
      exact ⟨e,hit,by simp [anchor,lhs.1 sign,rhs.1 up,got,id_]⟩

theorem left_answer (line : holds site) (labels : data.Valid n site) (part : site.Local p q)
    (mem : r∈p::part.live.records) (cap : part.live.records.length≤24)
    (choice : ch false x₀ p) (word : saved false x₀ low) :
    ∃z,ch false x₀ z ∧ (outward book data false x₀ low (n.atSite r)).ret=.ptr (n.atSite z) := by
  cases choice with
  | inside e inc arc near neg =>
    exact ⟨_,.inside e inc arc near neg,by simp [outward,word.2 e neg near]⟩
  | outside near sign =>
    obtain ⟨z,h,eq⟩ := seek_low line labels part mem cap near
    exact ⟨z,.outside h sign,by simp [outward,word.1 sign,eq,BridgeCode.name]⟩

theorem right_answer (line : holds site) (labels : data.Valid n site) (part : site.Local p q)
    (mem : r∈p::part.live.records) (cap : part.live.records.length≤24)
    (choice : ch true x₁ q) (word : saved true x₁ high) :
    ∃z,ch true x₁ z ∧ (outward book data true x₁ high (n.atSite r)).ret=.ptr (n.atSite z) := by
  cases choice with
  | inside e inc arc near neg =>
    exact ⟨_,.inside e inc arc near neg,by simp [outward,word.2 e neg near]⟩
  | outside near sign =>
    obtain ⟨z,h,eq⟩ := seek_high line labels part mem cap near
    exact ⟨z,.outside h sign,by simp [outward,word.1 sign,eq,BridgeCode.name]⟩

end Stations

end DCH.Merger.Physical.PaperReplace
