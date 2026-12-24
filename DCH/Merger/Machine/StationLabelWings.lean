module

public import DCH.Merger.GuardLandingSplit
public import DCH.Merger.CreateMarkerArchives
public import DCH.Merger.CreateRetainSite
public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.StationTransfer
import Mathlib.Tactic

/-! A re-established station keeps its exit fields on both wings. The active window writes the two shared endpoints explicitly. -/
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

open Set
variable {pins : Point → ℕ} {ps : List Point} {rows : List MarkerRead.Row}

variable {ms : List StationMark} {cur : StationMark} {z : Point}

variable {f j' e : SiteEnd S V H} {prev : Sites tab f j'} {n' : Names}
  {old now : GuideFields}

variable {aa bb first stop : SiteEnd S V G}
  {base : Sites tab aa bb} {piece : base.Local first stop}
  {len : ℕ} {patch : ArchivePatch piece site len}
  {K : Finset Shortcut} {oldTab : CandidateTable V}
  {prior : Opposite (K:=K) oldTab base.bands} {l r' : Point} {view : SpliceView}
local notation "fringe_" => FringeInput piece prior view l r' T

theorem same_ends (edit : view.Valid V T) (shrunk : upperClosure T⊆upperClosure V)
    {u : SiteEnd S V G} {w : End} (stable : StableEnd view u) (eq : ownerKey w=ownerKey u) :
    exits w=exits u := by
  have same : w=retype edit shrunk u stable :=
    SiteEnd.column_injective (congrArg Prod.fst ((key_point eq).trans (retype_point edit shrunk u stable).symm))
  rw [same]
  cases u <;> rfl

theorem wings_same (fr : fringe_) (br : patch.Brackets l r')
    (agree : ∀k,k∈keys patch.old.front ∨ k∈keys patch.old.back → n'.dataFor k=n.dataFor k) :
    SameMarks n n' patch.old.front patch.window.before ∧ SameMarks n n' patch.old.back patch.window.after := by
  have low := patch.old.left.left_safe fr.first (patch.lowColumn.symm.trans_lt br.1)
  have high := patch.old.right.right_safe fr.last (br.2.trans_eq patch.highColumn)
  have safe := patch.old.localPart.stable_wings fr.edit fr.left fr.right fr.oldGP fr.oldDis fr.apart
  exact ⟨⟨(outer_keys patch).1,fun k m => congrArg address (agree k (.inl m)),
      fun u m _ _ eq => same_ends fr.edit fr.shrink (safe.1 low u m) eq⟩,
    ⟨(outer_keys patch).2,fun k m => congrArg address (agree k (.inr m)),
      fun u m _ _ eq => same_ends fr.edit fr.shrink (safe.2 high u m) eq⟩⟩

theorem station_at (line : holds site) {p : End} (mem : p∈a::site.records) :
    ∃z,book (n.atSite p)=some z ∧ z.seed.origin=p.point := by
  obtain ⟨l,r,eq⟩ := site.splitAt p mem
  rw [eq] at line
  obtain ⟨z,ready⟩ := line.split.1.last
  exact ⟨z,ready.read_,ready.seed.1⟩

theorem station_id (line : holds site) {p q : End}
    (mp : p∈a::site.records) (mq : q∈a::site.records)
    (id_ : n.atSite p=n.atSite q) : p=q := by
  obtain ⟨z,h,hz⟩ := station_at line mp
  obtain ⟨w,f,hw⟩ := station_at line mq
  rw [id_,f] at h
  obtain rfl := Option.some.inj h
  exact SiteEnd.column_injective (congrArg Prod.fst (hz.symm.trans hw))

theorem exit_split (labels : data.Valid n site) (part : site.Local p q) :
    data.Valid n part.before ∧ data.Valid n part.after := by
  rw [part.same] at labels
  exact ⟨labels.split.1,labels.split.2.split.2⟩

theorem Refreshed.assembled (line : holds site) (part : site.Local p q)
    (saved : old.exits.Valid n part.before) (tail : old.exits.Valid n part.after)
    (run : Refreshed n part.live old now ps) : now.exits.Valid n site := by
  intro u mu
  by_cases live : n.atSite u∈(keys part.live).map n.id
  · obtain ⟨k,m,eq⟩ := List.mem_map.mp live
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    have id_ : w=u := station_id line ((site.index w).mp (interval_member part mw)) mu eq
    exact id_ ▸ run.exits w mw
  rw [run.retained _ live]
  rw [part.same,Sites.append_records,Sites.append_records,←List.cons_append] at mu
  rcases List.mem_append.mp mu with h|h
  · exact saved _ h
  rcases List.mem_append.mp h with m|m
  · exact (live (List.mem_map.mpr ⟨_,List.mem_map_of_mem (f:=ownerKey) (List.mem_cons_of_mem p m),rfl⟩)).elim
  exact tail _ (List.mem_cons_of_mem _ m)

end Stations

end DCH.Merger.Physical.PaperReplace
