module

public import DCH.Merger.Machine.ReplaceQueuedSites
public import DCH.Merger.Machine.ReplaceArchiveReturn

/-! Allocation of the new sites preserves all public, guard and
ray-directory words used for the finite comparison. Fresh sites are
disjoint from the original and newly emitted event records. -/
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
  {x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch u}

structure BridgeEntry.LiveRows (ent : BridgeEntry post prior v room) (h : Storage) (dir : ℕ)
    (addr : Tagged→ℕ) (pub : Point→EndRow) : Prop where
  public_ : ∀j,post.publicRow j → j∈h.keys
  slots : ∀q g,room q g∈h.keys
  events : ∀a∈I.eventSet,addr a∈h.keys
  directory : dir∈h.keys
  fresh : ∀a∈finiteTags (J) \ finiteTags I,(pub a.point).addr∈h.keys

theorem BridgeEntry.Boundaries.live {pub} (rows : ent.Boundaries s dir addr pub)
    (old_ : ent.ProtectedEvents dir addr) : ent.LiveRows s.heap dir addr pub := by
  refine ⟨fun j m => live_at_zero (ent.public_live m) (rows.frame.public_ _ m _),
    fun q g => live_at_zero (ent.allRooms q g) (rows.frame.slots q g _ (.inl (by decide))),
    fun a m => live_at_zero (old_.event a m).1 (rows.frame.event a m 0 (.inl (by decide))),?_,?_⟩
  · exact live_at_zero old_.directory.1 (rows.frame.directory (false,false))
  · intro a m
    obtain ⟨b,_,_,_,rd,_⟩ := (rows.born a m).2.pair
    exact Retained.read_live rd

theorem BridgeEntry.LiveRows.private_ {pub} (live : ent.LiveRows s.heap dir addr pub)
    {j} (off : j∉s.heap.keys) : post.archivePrivate room dir addr pub j := by
  refine ⟨fun m => off (live.public_ _ m),fun q g eq => off (eq ▸ live.slots q g),fun eq => off (eq.symm ▸ live.directory),
    fun a m eq => off (eq.symm ▸ live.events _ m),fun a m eq => off (eq.symm ▸ live.fresh _ m)⟩

theorem WindowPlan.Assembled.boundaries (job : plan.Assembled s oldRows x) (rows : ent.Boundaries s dir addr plan.pub)
    (live : ent.LiveRows s.heap dir addr plan.pub) : ent.Boundaries u dir addr x.pub := by
  have al := job.allocation
  have dirCopy := site_read al live.directory
  rw [show x.pub=plan.pub from congrArg WindowPlan.pub job.parent]
  refine ⟨⟨fun j m f => (site_read al (live.public_ j m) f).trans (rows.frame.public_ j m f),
    fun q g f m => (site_read al (live.slots q g) f).trans (rows.frame.slots q g f m),
    fun z mz f mf => (site_read al (live.events z mz) f).trans (rows.frame.event z mz f mf),
    fun i => (dirCopy _).trans (rows.frame.directory i),
    fun i m => (job.ports i m).trans (rows.frame.ports i m)⟩,
    fun i => (dirCopy _).trans (rows.fingers i),rows.located,?_⟩
  intro z m
  obtain ⟨fresh,⟨q,id,meet,source_,a,b,c,d⟩⟩ := rows.born z m
  exact ⟨fresh,⟨q,id,meet,source_,allocated_read al a,allocated_read al b,allocated_read al c,allocated_read al d⟩⟩

theorem WindowPlan.Assembled.size (job : plan.Assembled s oldRows x) :
    u.size=s.size+patch.window.live.records.length := by
  have size := job.allocation.size
  rw [List.length_map,x.image.length_eq] at size
  exact size

end DCH.Merger.Physical.PaperReplace
