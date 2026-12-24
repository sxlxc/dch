module

public import DCH.Merger.SourceFaceWrites
public import DCH.Merger.Machine.SourceFaceStation
public import DCH.Merger.Machine.ReplacePairedArchive
import Mathlib.Tactic

/-! Both alternatives of the reverse crossing read follow from the stationary source ports and station list. The station list is needed only at actual equality records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

open SourceFace
variable {slots : SourceFace.Slots} {i : ℕ} {aux : ReverseFingers}

open Historical OracleArray
variable {S : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {sta : EdgeTape (UpperChain S) EdgeLabels} {book : StationStore}
  {a b : SiteEnd S T G} {site : Sites tab a b} {names : SiteEnd S T G → ℕ}
  {port : SiteEnd S T G → EndPort} {faces : Point → EndRow}
  {e : EdgeEquality S T G} {z : StationNode}

open GuardIndex

theorem recorded_face (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure T))
    (inside : InteriorDomain S T a.point b.point)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (reach : e.point.1∈Set.Icc a.point.1 b.point.1) :
    ∃f : EdgeEquality S T G,SiteEnd.equality f∈a::site.records ∧ f.point=e.point := by
  rcases site.order.eq_or_lt with same|width
  · have col : e.point.1=a.point.1 := (reach.2.trans_eq same.symm).antisymm reach.1
    have eq := SiteEnd.column_injective (a₁:=.equality e) (a₂:=a) col
    exact ⟨e,List.mem_cons.mpr (.inl eq),rfl⟩
  have model := RoofSite.on_domains gp dis cuts inside
  obtain ⟨f,mem,eq⟩ := Finset.mem_image.mp
    ((site.front_index model width gp dis cuts inside reach).mpr
      ⟨e.front,(front_unchanged cuts e.inner).mp e.facing⟩)
  refine ⟨f,(site.index _).mp ?_,eq⟩
  simp [GuardIndex.ends,mem]

theorem port_fingers (points : xs.map Cell.point=UpperChain S) (src : OriginTape xs sta)
    (index : PortIndex xs S K slots) (line : StationLine book names port site)
    (addr : ∀g,names (.equality g)=(faces g.point).addr)
    (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure T))
    (back : ∀k∈K,k.Local (upperClosure T) (upperClosure S))
    (inside : InteriorDomain S T a.point b.point)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (mark : ∀e : EdgeEquality S T G,e.point.1∈Set.Icc a.point.1 b.point.1)
    {thread : Point → Incident} (links : RowViews S K thread) :
    (fingerView book sta slots thread).Valid xs faces S T G K := by
  have linked : PortIndex.Linked (fingerView book sta slots thread) S K slots := ⟨thread,links,fun _ => rfl⟩
  refine ⟨fun _ _ arc lt => index.raw points linked arc lt,?_⟩
  intro e
  obtain ⟨f,mem,eq⟩ := recorded_face (e:=e) (site:=site) cuts inside gp dis (mark e)
  obtain ⟨z,held⟩ := held_of_mem line mem
  rw [←eq,←addr f]
  exact saved_ready points src held.seed held.read_ rfl index linked back

end ClipAccess

end DCH.Merger.Physical.PaperReplace
