module

public import DCH.Merger.SearchSpineAnchor
import Mathlib.Tactic

/-! Each exit of the guard search returns an actual site of the
consumed interval. In particular the simulation respects equal exit
columns without requiring a tie-breaking assumption. -/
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

theorem Along.to_edge (ok : Along g b book names data part.live)
    (mem : z∈i::part.live.records) (cap : part.live.records.length≤24)
    (near : Stations.eligible d h (if d then j else i)) :
    ∃y∈i::part.live.records, Match g b book names data d h z y := by
  obtain ⟨pre,post,eq⟩ := part.live.splitAt z mem
  rw [eq] at ok cap ⊢
  rw [Sites.append_records,List.length_append] at cap
  rw [Sites.append_records]
  cases d with
  | false =>
    obtain ⟨y,my,m⟩ := ok.split.1.from_right near (by omega)
    exact ⟨y,by rw [←List.cons_append]; exact List.mem_append_left _ my,m⟩
  | true =>
    obtain ⟨y,my,m⟩ := ok.split.2.from_left near (by omega)
    refine ⟨y,?_,m⟩
    rcases List.mem_cons.mp my with rfl|hit
    · rw [←List.cons_append]
      exact List.mem_append_left _ pre.last_record
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hit)

theorem Along.answer (ok : Along g w.point book names data part.live) (line : line_)
    (mem : z∈i::part.live.records) (cap : part.live.records.length≤24)
    (choice : ch d h (if d then j else i)) (word : slot_ d h saved)
    (link : reg_ saved saved') :
    ∃y∈i::part.live.records,
      (Stations.outward book data d h saved (names.atSite z)).ret=.ptr (names.atSite y) ∧
      (outward g d h saved' (address w.point z)).ret=some (address w.point y) := by
  have seen : (if d then j else i)∈i::part.live.records := by
    split
    · exact part.live.last_record
    · exact List.mem_cons_self
  generalize he : (if d then j else i)=e at choice seen
  cases choice with
  | inside e inc _ near neg =>
    have eq := word.2 e neg near
    have new := link.ptr line ((ss.index _).mp inc) eq
    exact ⟨_,seen,by simp [Stations.outward,eq],by simp [outward,new]⟩
  | outside near sign =>
    have eq := word.1 sign
    have hit : Stations.eligible d h (if d then j else i) := by rw [he]; exact near.2.1
    obtain ⟨y,my,old,new⟩ := ok.to_edge mem cap hit
    exact ⟨y,my,by simp [Stations.outward,eq,old,Physical.BridgeCode.name],
      by simp [outward,link.nil eq,new]⟩

end Spine
end DCH.Merger.ReversePatch
