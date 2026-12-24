module

public import DCH.Merger.SearchSpineAnswers
import Mathlib.Tactic

/-! The guarded walk reads the same two addresses as the previously
specified entry call, even when more than one station is nearest. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {book : StationStore} {names : Stations.Names} {data : Stations.Exits}
  {d : Bool} {h : ℝ} {es : List (SiteEnd S T H)} {fuel : ℕ} {z : SiteEnd S T H}

open PointerMachine ClipAccess
variable {guide : Stations.Guide} {nameAt : SiteEnd S T H → ℕ}
  {lo hi saved : Word} {left right saved' : Option Ref} {pins : Point → Ref}
  {contacts : SourceFace.Slots} {ps : List Point} {src : List Physical.Cell}
  {a₀ a₁ a₂ : Physical.Cell} {old : List CutGuard}

variable {legacy : Point → ℕ} {x₀ x₁ mid : ℝ}
local notation "ch" d:max h:max e:max => Choice d (Sites.certs ss) (Sites.equalities ss) h mid e
local notation "slot_" d:max h:max e:max => WorkingGuard.Slot d ss (Stations.Names.atSite names) h e
local notation "reg_" => Register ss (Stations.Names.atSite names)
local notation "line_" => StationLine book (Stations.Names.atSite names) (Stations.Names.port names) ss

theorem of_slot {y : End} (choice : ch d h y) (slot : WorkingGuard.Slot d ss nameAt h saved) :
    ∃r,Register ss nameAt saved r := by
  cases choice with
  | outside _ sign => exact ⟨none,slot.1 sign ▸ Register.empty⟩
  | inside e inc _ near neg =>
    exact ⟨_,.full ⟨_,(ss.index _).mp inc,slot.2 e neg near,rfl⟩⟩

theorem read_match (live : Resident g ss rev)
    (ok : guide.Valid ss src nameAt) (ready : Pinned ss pins)
    (tr : Triple src T a₀ a₁ a₂) (index : CreateShortcuts.Extents T H old)
    (contact : SourceFace.Covered T H a₀.point.1 a₂.point.1)
    (span_ : ∀x∈Icc u.point.1 w.point.1,InnerSpan (UpperChain S) x)
    (fr : FringeInput part rev v a₀.point a₂.point V)
    (shown : v.old∈upperVertices (S∪T : Finset Point))
    (ll : WorkingGuard.Slot false ss nameAt a₀.point.1 lo)
    (rr : WorkingGuard.Slot true ss nameAt a₂.point.1 hi)
    (low : Register ss nameAt lo left) (high : Register ss nameAt hi right)
    (hit : (guide.read a₀ a₁ a₂ lo hi).ret=(.ptr (nameAt i),.ptr (nameAt j))) :
    (readGuards g pins guide.contacts a₀ a₁ a₂ left right).ret=
      (some (address w.point i),some (address w.point j)) := by
  obtain ⟨z,m,oldStart,newStart⟩ := anchor_start ok ready tr index contact span_ fr ll rr low high
  have walk := live.along fr shown ok.line ok.labels
  have cap := part.station_bound fr.edit fr.left fr.right fr.first fr.last fr.cuts
    fr.oldGP fr.oldDis fr.separate
  rw [←ok.names] at ll rr low high hit
  obtain ⟨y,my,old₁,one⟩ := walk.answer ok.line m cap (d:=false) fr.first ll low
  obtain ⟨y',my',old₂,two⟩ := walk.answer ok.line m cap (d:=true) fr.last rr high
  simp only [Stations.Guide.read,TimeM.ret_bind,TimeM.ret_pure,oldStart,old₁,old₂,
    Prod.mk.injEq] at hit
  have same₁ : address w.point y=address w.point i :=
    Hosts.functional ok.line ⟨y,(ss.index _).mp (Stations.interval_member part my),rfl,rfl⟩
      ⟨i,(ss.index _).mp fr.first.record,hit.1,rfl⟩
  have same₂ : address w.point y'=address w.point j :=
    Hosts.functional ok.line ⟨y',(ss.index _).mp (Stations.interval_member part my'),rfl,rfl⟩
      ⟨j,(ss.index _).mp fr.last.record,hit.2,rfl⟩
  simp only [readGuards,TimeM.ret_bind,TimeM.ret_pure,newStart,one,two,same₁,same₂]

end Spine
end DCH.Merger.ReversePatch
