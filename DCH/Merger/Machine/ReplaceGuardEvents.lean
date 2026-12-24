module

public import DCH.Merger.Machine.LostEqualityRekey
public import DCH.Merger.Machine.ReplaceDraftRouting

/-! Every equality guard in the bracketed archive is a finite
event, including the initial guard. The old archive can therefore be
read with the extended owner map during installation of the new one. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}


variable {x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))} {phaseWork : ℕ}
  {P : Set ℕ} {pub : Point→EndRow} {oldRows : List SiteRow} {stop : Word}

variable {owners : Point→OwnerPair} {edges : Point→Proposal} {items : Point→Binding} {cost : ℕ} {u : Mem}
local notation "inner_" => interior patch.window.live
local notation "prev_" => patch.old.localPart.live
local notation "change_" => finiteTags (J) \ finiteTags I

local notation "cur_" => headTo stop oldRows
local notation "known_" => knownOwners I owners
local notation "batch_" => BatchResult d cur_ stop s inner_ edges known_ u items cost

local notation "ran_" => BatchResult d cur_ stop v inner_ edges known_ u items cost
local notation "result_" => crossReturn t u
local notation "updated_" => publishedPairs I owners items
local notation "pub_" => publicEvent updated_

variable {selected : Point→ℕ} {start : ℕ} {priorRows : List SiteRow} {faces : Point→EndRow}
  {D : Set Point} {loc inc : Point→ℕ}
local notation "prior_" => MarkedSites v.heap faces (publicEvent owners) (guardOf d selected owners) whole start priorRows P D loc inc d
local notation "guards_" => guardOf d selected updated_
local notation "active_" => first::after_.records
local notation "right_" => patch.window.live.rightCrossings
local notation "keys_" => patch.low::patch.window.live.records

theorem WindowGeometry.old_guard (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (ok : I.Legal)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I)
    {q} (m : q∈crossingPoints whole) : finiteTag q∈finiteTags I := by
  obtain ⟨z,mz,val⟩ := List.mem_filterMap.mp m
  have range : z.point.1∈Set.Icc a.point.1 b.point.1 := by
    rcases List.mem_cons.mp mz with rfl|mz
    · exact ⟨le_rfl,x.width.le⟩
    · exact ⟨(whole.record_range _ mz).1.le,(whole.record_range _ mz).2⟩
  obtain ⟨one,two⟩ := x.dom _ range
  cases z with
  | selected => simp [ownerKey,crossingOf] at val
  | equality g =>
    obtain rfl : g.point=q := by simpa [ownerKey,crossingOf] using val
    refine Finset.mem_filter.mpr ⟨(finite_member ok gp ex d (z:=finiteTag g.point) rfl).mpr ?_,rfl⟩
    exact ⟨((upperHull_iff_graph_or_ray g.point).mp g.front).resolve_right (fun ray => ray.2.1 one),
      ((upperHull_iff_graph_or_ray g.point).mp ((front_unchanged x.cutsOld g.inner).mp g.facing)).resolve_right
        (fun ray => ray.2.1 (span_before legal.shrinking two))⟩

theorem WindowGeometry.new_guard (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (legal : LegalReplace I d p L)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {g : EdgeEquality S T G} (m : SiteEnd.equality g∈active_) : finiteTag g.point∈finiteTags (J) := by
  rcases List.mem_cons.mp m with h|m
  · have at_ : g.point=a.point := (congrArg SiteEnd.point h).trans x.sameLow
    obtain ⟨one,two⟩ := x.dom g.point.1 (by rw [at_];exact ⟨le_rfl,x.width.le⟩)
    refine Finset.mem_filter.mpr ⟨(finite_member legal.result gp ex d (z:=finiteTag g.point) rfl).mpr ?_,rfl⟩
    rw [fixedSide]
    exact ⟨((upperHull_iff_graph_or_ray g.point).mp g.front).resolve_right (fun ray => ray.2.1 one),
      ((upperHull_iff_graph_or_ray g.point).mp ((front_unchanged x.cuts g.inner).mp g.facing)).resolve_right
        (fun ray => ray.2.1 two)⟩
  exact x.crossing legal gp ex (List.mem_map_of_mem (f:=ownerKey) m) rfl

theorem WindowGeometry.carry_sites (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (ok : I.Legal)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I)
    (before : prior_) (run : ran_) :
    MarkedSites u.heap faces pub_ guards_ whole start priorRows P D loc inc d := by
  apply MarkedSites.allocated run.alloc
  exact before.rekey (fun q m => by simp [publishedPairs,x.old_guard ok legal gp ex m])

theorem published_at {q} (run : ran_) (m : q∈inner_) : updated_ q=(items q).owners := by
  unfold publishedPairs
  split
  · rename_i hit
    exact ((run.data _ m).same _ (by simp [knownOwners,hit])).symm
  · rfl

end DCH.Merger.Physical.PaperReplace
