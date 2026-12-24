module

public import DCH.Merger.SearchSpineGuide
import Mathlib.Tactic

/-! A saved contact directly supplies the starting address. If both
outer guards require a search, the first clipped port supplies the same
starting station in either representation. -/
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

theorem anchor_both (part : ss.Local i j) (line : line_)
    (lp : ch false x₀ i) (rq : ch true x₁ j)
    (lhs : slot_ false x₀ lo) (rhs : slot_ true x₁ hi)
    (low : reg_ lo left) (high : reg_ hi right)
    (contact : x₀∈forwardZone S T H → ∃z,(SourceFace.earliest ps).ret=some z ∧
        z.1∈Icc x₀ x₁ ∧ ∃e,ss.Landing z.1 e ∧ legacy z=names.atSite e ∧ pins z=address w.point e) :
    ∃e∈i::part.live.records, (Stations.anchor legacy ps lo hi).ret=names.atSite e ∧
      (anchor pins ps left right).ret=address w.point e := by
  cases lp with
  | inside e inc _ near neg =>
    have eq := lhs.2 e neg near
    have new := low.ptr line ((ss.index _).mp inc) eq
    exact ⟨_,List.mem_cons_self,by simp [Stations.anchor,eq],by simp [anchor,new]⟩
  | outside prior sign =>
    have eq := lhs.1 sign
    have empty := low.nil eq
    cases rq with
    | inside e inc _ near neg =>
      have hit := rhs.2 e neg near
      have new := high.ptr line ((ss.index _).mp inc) hit
      exact ⟨_,part.live.last_record,by simp [Stations.anchor,eq,hit],by simp [anchor,empty,new]⟩
    | outside after up =>
      have eq' := rhs.1 up
      obtain ⟨z,got,pos,e,land,id_,new⟩ := contact sign
      have m := land.between (l:=(x₀,0)) (r':=(x₁,0)) part prior after pos
      exact ⟨e,m,by simp [Stations.anchor,eq,eq',got,id_],
        by simp [anchor,empty,high.nil eq',got,new]⟩

theorem anchor_start (ok : guide.Valid ss src nameAt) (ready : Pinned ss pins)
    (tr : Triple src T a₀ a₁ a₂) (index : CreateShortcuts.Extents T H old)
    (contact : SourceFace.Covered T H a₀.point.1 a₂.point.1)
    (span_ : ∀x∈Icc u.point.1 w.point.1,InnerSpan (UpperChain S) x)
    (fr : FringeInput part rev v a₀.point a₂.point V)
    (ll : WorkingGuard.Slot false ss nameAt a₀.point.1 lo)
    (rr : WorkingGuard.Slot true ss nameAt a₂.point.1 hi)
    (low : Register ss nameAt lo left) (high : Register ss nameAt hi right) :
    let ps := readThree guide.contacts a₀ a₁ a₂
    ∃e∈i::part.live.records, (Stations.anchor guide.pins ps lo hi).ret=guide.names.atSite e ∧
      (anchor pins ps left right).ret=address w.point e := by
  rw [←ok.names] at ll rr low high
  apply anchor_both part ok.line fr.first fr.last ll rr low high
  intro sign
  have range_ : Icc a₀.point.1 a₂.point.1⊆Icc u.point.1 w.point.1 :=
    Icc_subset_Icc fr.low.1 fr.high.2
  have info := tr.contacts index ok.index
  have vert := (source_adjacent tr.points tr.left tr.before).1
  obtain ⟨z,found,vz,pos,zone⟩ := info.first_zone index contact fr.cuts vert sign
    (fun x h => span_ x (range_ h))
  obtain ⟨e,land,old⟩ := ok.pinned z vz (range_ pos) zone
  obtain ⟨e',land',new⟩ := ready z vz (range_ pos) zone
  have same := land.unique land'
  subst e'
  exact ⟨z,found,pos,e,land,old,new⟩

end Spine
end DCH.Merger.ReversePatch
