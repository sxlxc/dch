module

public import DCH.Merger.Machine.LostEqualityRunStream
public import DCH.Merger.Machine.ReplaceGuardLayout

/-! The writer only changes private owner slots of the chosen
phase window. Reuse the protected atlas, sources and birth targets
through that same run. The low and high registers are outputs. -/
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

variable {plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch} {oldRows : List SiteRow} {u : Mem}
local notation "ds" => drafts plan.nextFaces patch.window.live
local notation "targets_" => targets plan.owner ds
local notation "start_" => prime s (plan.owner (ownerKey patch.low)) (plan.owner (ownerKey patch.high))

theorem WindowPlan.target_unique (plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch) :
    (targets plan.owner (drafts plan.nextFaces patch.window.live)).Nodup := by
  have nd := (List.nodup_cons.mp plan.separate).2
  have window : after_.records=patch.window.before.records++(patch.window.live.records++patch.window.after.records) := by
    simpa only [Sites.append_records] using congrArg Sites.records patch.window.same
  rw [window,List.map_append,List.map_append] at nd
  rw [target_names]
  exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1

theorem WindowPlan.target_member {i} (m : i∈targets_) :
    ∃z∈first::after_.records,plan.owner (ownerKey z)=i := by
  rw [target_names] at m
  obtain ⟨z,mz,id⟩ := List.mem_map.mp m
  have window : after_.records=patch.window.before.records++(patch.window.live.records++patch.window.after.records) := by
    simpa only [Sites.append_records] using congrArg Sites.records patch.window.same
  exact ⟨z,.tail _ (window ▸ List.mem_append_right _ (List.mem_append_left _ mz)),id⟩

theorem QueueLayout.guards (lay : QueueLayout plan post room dir addr oldRows) {i} (m : i∈targets_) :
    post.archivePrivate room dir addr plan.pub i ∧ i∉oldRows.map SiteRow.addr := by
  obtain ⟨z,mz,rfl⟩ := WindowPlan.target_member m
  exact ⟨lay.owner z mz,lay.ownerAway z mz⟩

theorem QueueLayout.frame (lay : QueueLayout plan post room dir addr oldRows)
    (rows : ent.Boundaries s dir addr plan.pub) (f : FeedFrame start_ u targets_) :
    ent.Boundaries u dir addr plan.pub := by
  have dirKeep (field) := f.2.1 dir field (.inl (fun m => (lay.guards m).1.2.2.1 rfl))
  refine ⟨⟨fun j mj g => (f.2.1 _ _ (.inl (fun m => (lay.guards m).1.1 mj))).trans (rows.frame.public_ j mj g),
    fun q side g ok =>
      (f.2.1 _ _ (.inl (fun m => (lay.guards m).1.2.1 q side rfl))).trans (rows.frame.slots q side g ok),
    fun z mz g ok =>
      (f.2.1 _ _ (.inl (fun m => (lay.guards m).1.2.2.2.1 z mz rfl))).trans (rows.frame.event z mz g ok),
    fun i => (dirKeep _).trans (rows.frame.directory i),
    fun j mj => (f.prime_ports j mj).trans (rows.frame.ports j mj)⟩,
    fun i => (dirKeep _).trans (rows.fingers i),rows.located,?_⟩
  intro z mz
  obtain ⟨fresh,⟨q,id,meet,pair,a,b,c,d⟩⟩ := rows.born z mz
  have same (g) := f.2.1 (plan.pub z.point).addr g (.inl (fun m => (lay.guards m).1.2.2.2.2 z mz rfl))
  exact ⟨fresh,⟨q,id,meet,pair,(same _).trans a,(same _).trans b,(same _).trans c,(same _).trans d⟩⟩

end DCH.Merger.Physical.PaperReplace
