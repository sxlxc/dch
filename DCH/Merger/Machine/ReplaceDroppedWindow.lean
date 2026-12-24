module

public import DCH.Merger.Machine.ReplacePreparedWindow
public import DCH.Merger.Machine.LostEqualityEraseSites

/-! The old site interval remains traversable after finite queues
have been linked. Only its own predecessor link was redirected. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality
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

variable {x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s}
  {k : Mem} {dest : Tagged→ℕ} {h : Storage}
local notation "rows_" => x.w.before++x.middle++x.w.after_
local notation "keys_" => List.map (fun z => x.owner (ownerKey z)) (first::after_.records)
local notation "pass_" => Committed I (I.replace d p L) d s k x.P x.prev x.stamps x.pub lost born

def PreparedWindow.retained (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s) := x.w.before++x.middle++x.w.after_

def PreparedWindow.dead (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s) := x.w.middle.map SiteRow.addr

/-- The archive owns its header and site cells, its directional
face snapshots, and guard records outside the two room tables.
Selected owners may use the first room of the selected point. -/
def SplicePost.archivePrivate (post : SplicePost was t I d p L root l r A B es xs slots)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (pub : Point→EndRow) (j : ℕ) :=
  ¬post.publicRow j ∧ (∀q g,room q g≠j) ∧ j≠dir ∧ (∀z∈I.eventSet,j≠addr z) ∧
    ∀z∈finiteTags (J) \ finiteTags I,j≠(pub z.point).addr

structure Droppable (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s) (post : SplicePost was t I d p L root l r A B es xs slots)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) : Prop where
  old : ∀i∈x.dead,post.archivePrivate room dir addr x.pub i
  middle : ∀v∈x.middle,v.addr∉x.dead
  owners : ∀i∈(first::after_.records).map (fun z => x.owner (ownerKey z)),i∉x.dead
  sources : ∀v∈x.retained,∀i j,v.ends=some (i,j) → ∀e∈[i,j],∀ab∈e.edge,
    OffShell x.dead x.loc ab.1 ∧ OffShell x.dead x.loc ab.2

private theorem segment_words {stop vs P pub ks}
    (links : Segment h stop vs) (marks : Marks h P pub ks vs) :
    OldSites h P (vs.map SiteRow.addr) ∧ Links h 1 (vs.map SiteRow.addr) stop ∧
    ∀j∈vs.map SiteRow.addr,Word.ptr j≠stop := by
  induction marks with
  | nil => exact ⟨(by intro _ m;cases m),trivial,(by intro _ m;cases m)⟩
  | @cons a b as_ bs mark _ ih =>
    obtain ⟨data,tail,off⟩ := ih links.2.2
    have next : headTo stop bs=nextAt (bs.map SiteRow.addr) stop := by cases bs <;> rfl
    refine ⟨?_,⟨next ▸ links.1.1,tail⟩,?_⟩
    · intro j m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨mark.sitePrivate,_,links.1.2.1⟩
      · exact data _ m
    · intro j m
      rcases List.mem_cons.mp m with rfl|m
      · exact links.2.1
      · exact off _ m

theorem PreparedWindow.old_distinct (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s) :
    ((x.start::x.w.before.map SiteRow.addr)++(x.dead++x.w.after_.map SiteRow.addr)).Nodup := by
  simpa only [PreparedWindow.dead,List.map_append,List.cons_append,List.append_assoc] using x.prior.resident.unique

theorem PreparedWindow.old_nodup (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s) : x.dead.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp x.old_distinct).2.1).1

theorem PreparedWindow.old_away (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s) {j} (m : j∈x.dead) :
    j≠x.start ∧ j≠x.prev ∧ j∉x.w.before.map SiteRow.addr ∧ j∉x.w.after_.map SiteRow.addr := by
  obtain ⟨_,nd,off⟩ := List.nodup_append.mp x.old_distinct
  have split_ := off _ (predecessor_mem x.start x.w.before) j (List.mem_append_left _ m)
  exact ⟨(off _ List.mem_cons_self j (List.mem_append_left _ m)).symm,split_.symm,
    fun hit => off j (.tail _ hit) j (List.mem_append_left _ m) rfl,fun hit => (List.nodup_append.mp nd).2.2 j m j hit rfl⟩

theorem Droppable.retained (safe : Droppable x post room dir addr) {v} (mem : v∈x.retained) : v.addr∉x.dead := by
  intro hit
  have off := x.old_away hit
  rcases List.mem_append.mp mem with m|m
  · rcases List.mem_append.mp m with m|m
    · exact off.2.2.1 (List.mem_map_of_mem (f:=SiteRow.addr) m)
    · exact safe.middle _ m hit
  · exact off.2.2.2 (List.mem_map_of_mem (f:=SiteRow.addr) m)

theorem Droppable.queue (safe : Droppable x post room dir addr) (pass : pass_)
    (rows : ent.Boundaries s dir addr x.pub) {j} (m : j∈x.dead) :
    j∉addresses (lost++born) := by
  have old_ := safe.old _ m
  intro hit
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp hit
  rcases List.mem_append.mp mr with ml|mb
  · exact old_.2.2.2.1 _ (Finset.mem_filter.mp (pass.removed ml)).1
      ((pass.named _ mr).trans (rows.located _ (pass.removed ml)))
  · exact old_.2.2.2.2 _ (pass.born_tag mb) (pass.named _ mr)

theorem Droppable.links (safe : Droppable x post room dir addr) (pass : pass_)
    (rows : ent.Boundaries s dir addr x.pub) :
    OldSites k.heap x.P x.dead ∧ Links k.heap 1 x.dead (rowHead x.w.after_) ∧
    ∀i∈x.dead,Word.ptr i≠rowHead x.w.after_ := by
  obtain ⟨old_,links,off⟩ := segment_words x.w.links (x.w.markers x.prior.marks).2.1
  have copy (j) (m : j∈x.dead) (f : Fin F) (small : f.val<4) : read k.heap j f=read s.heap j f :=
    pass.writes.frame j f (.inl (old_ _ m).1) (.inl (x.old_away m).2.1)
      (.inr (by rintro rfl;contradiction)) (.inl (safe.queue pass rows m))
  refine ⟨?_,links.copy (fun j m => copy j m 1 (by decide)),off⟩
  intro i m
  obtain ⟨out,u,rd⟩ := old_ i m
  exact ⟨out,u,(copy i m 0 (by decide)).trans rd⟩

end DCH.Merger.Physical.PaperReplace
