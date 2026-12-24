module

public import DCH.Merger.Machine.StationPaste
public import DCH.Merger.Machine.LostEqualityArchivePatch
import Mathlib.Tactic

/-! Match a historical archive patch to a physical station splice. Both boundary keys are retained, including in the one-station case. -/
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

variable {n n' : Names} {pre tail : List SiteKey} {vs : List Stamp}

variable {f g p q : SiteEnd S V G} {whole : Sites tab f g} {part : whole.Local p q}
  {len : ℕ} {patch : ArchivePatch part site len}

theorem key_last (w : Sites tab a b) : (keys w).getLast?=some (ownerKey b) := by
  induction w with
  | done => rfl
  | step _ _ ih => simpa [keys,Sites.records] using ih

theorem outer_keys (patch : ArchivePatch part site len) :
    keys patch.window.before=keys patch.old.front ∧ keys patch.window.after=keys patch.old.back := by
  have pre_ := congrArg (List.map Prod.fst) patch.prefixKeys
  have post_ := congrArg (List.map Prod.fst) patch.suffixKeys
  rw [←record_owner_keys,←record_owner_keys] at pre_ post_
  exact ⟨congrArg₂ List.cons patch.initial pre_,congrArg₂ List.cons patch.highOwner post_⟩

theorem key_window {x y : SiteEnd S T G} (part : site.Local x y) (l : List SiteKey)
    (prefix_ : keys part.before=l++[ownerKey x]) :
    keys site=l++keys part.live++part.after.records.map ownerKey := by
  change keys site=l++(ownerKey x::part.live.records.map ownerKey)++part.after.records.map ownerKey
  refine (congrArg keys part.same).trans ?_
  simp only [keys,List.map_cons] at prefix_ ⊢
  rw [Sites.append_records,Sites.append_records,List.map_append,List.map_append,
    ←List.append_assoc,←List.cons_append,←List.cons_append,prefix_]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem station_splice (patch : ArchivePatch part site len)
    (saved : StationLine book n.atSite n.port whole)
    (agree : ∀k,k∈keys patch.old.front ∨ k∈keys patch.old.back → n'.dataFor k=n.dataFor k)
    (nd : ((keys site).map n'.id).Nodup) (ok : Aligned S n' (keys patch.window.live) vs) :
    let result := write book vs
    StationLine result.ret n'.atSite n'.port site ∧ result.time=16*patch.window.live.records.length+21 := by
  obtain ⟨front,_,back⟩ := saved.slice patch.old.localPart
  have lhs : Line S book n' (keys patch.old.front) :=
    ((station_iff _).mp front).relabel (fun k m => agree k (.inl m))
  have rhs : Line S book n' (keys patch.old.back) :=
    ((station_iff _).mp back).relabel (fun k m => agree k (.inr m))
  rw [←(outer_keys patch).1] at lhs
  rw [←(outer_keys patch).2] at rhs
  obtain ⟨l,prefix_⟩ := List.getLast?_eq_some_iff.mp (key_last patch.window.before)
  rw [prefix_] at lhs
  have shape := key_window patch.window l prefix_
  rw [shape] at nd
  obtain ⟨ready,paid⟩ := splice (x:=ownerKey patch.low) rfl (key_last patch.window.live)
    lhs rhs nd ok
  refine ⟨(station_iff _).mpr (by rw [shape];exact ready),?_⟩
  simp only [keys,List.length_map,List.length_cons] at paid
  omega

end Stations

end DCH.Merger.Physical.PaperReplace
