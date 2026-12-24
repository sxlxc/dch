module

public import DCH.Merger.Machine.ReplaceAllocationFrame

/-! Derive protection of every stamp and the relink predecessor
from the original archive and the phase guards. Read the middle's
addresses from the allocation trace, independently of their values. -/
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

structure QueueLayout (plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch) (post : SplicePost was t I d p L root l r A B es xs slots)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (oldRows : List SiteRow) : Prop where
  header : post.archivePrivate room dir addr plan.pub plan.start
  prior : ∀v∈oldRows,post.archivePrivate room dir addr plan.pub v.addr
  owner : ∀z∈first::after_.records,post.archivePrivate room dir addr plan.pub (plan.owner (ownerKey z))
  ownerAway : ∀z∈first::after_.records,plan.owner (ownerKey z)∉oldRows.map SiteRow.addr
  face : ∀g : EdgeEquality S T G,SiteEnd.equality g∈first::after_.records →
    let face := plan.nextFaces g.point
    post.archivePrivate room dir addr plan.pub face.addr ∧
      ∀pair∈face.edge,pair.1∈post.chain false++post.chain true ∧ pair.2∈post.chain false++post.chain true
  domain : ∀q∈(J).points,q∈plan.D ∧ plan.inc q=room q true
  public_ : ∀i,post.publicRow i → i∉plan.P
  rooms : ∀q,room q false∉plan.P
  events : ∀z∈I.eventSet,addr z∉plan.P
  directory : dir∉plan.P

theorem WindowPlan.Assembled.commit (job : plan.Assembled s oldRows x)
    (ent : BridgeEntry post prior v room) (lay : QueueLayout plan post room dir addr oldRows) :
    ent.CommitLayout dir addr x.P x.prev x.stamps := by
  have eq := job.parent
  subst plan
  have pred : post.archivePrivate room dir addr x.pub x.prev := by
    rcases List.mem_cons.mp (predecessor_mem x.start x.w.before) with id|mem
    · unfold PreparedWindow.prev;rw [id];exact lay.header
    obtain ⟨v,m,id⟩ := List.mem_map.mp mem
    unfold PreparedWindow.prev
    rw [←id]
    exact lay.prior v (job.parts ▸ List.mem_append_left _ (List.mem_append_left _ m))
  have stamp (j) (m : j∈x.stamps.map Prod.snd) : post.archivePrivate room dir addr x.pub j := by
    rw [x.owners] at m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    have window : after_.records=patch.window.before.records++(patch.window.live.records++patch.window.after.records) := by
      simpa only [Sites.append_records] using congrArg Sites.records patch.window.same
    exact lay.owner z (.tail _ (window ▸ List.mem_append_right _ (List.mem_append_left _ mz)))
  exact ⟨fun j m => ⟨lay.public_ j m,fun id => pred.1 (id ▸ m),fun hit => (stamp j hit).1 m⟩,
    fun q => ⟨lay.rooms q,pred.2.1 q⟩,fun z m => ⟨lay.events _ m,Ne.symm (pred.2.2.2.1 z m)⟩,
    lay.directory,Ne.symm pred.2.2.1,fun h => (stamp _ h).2.2.1 rfl⟩

theorem PreparedWindow.full_image (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s) :
    SiteImage (fun e => x.nextFaces e.point) after_ x.retained := by
  let w := reuse_window patch x.faces x.nextFaces x.wings x.w x.middle x.image x.segment x.data
  have full := w.first.append (w.changed.append w.last)
  exact Eq.mpr (congrArg (fun ss => SiteImage (fun e => x.nextFaces e.point) ss x.retained) patch.window.same)
    (by simpa only [w,reuse_window,PreparedWindow.retained,List.append_assoc] using full)

theorem face_member {U W : Finset Point} {G : Finset Shortcut} {tab : CandidateTable U}
    {a b : SiteEnd U W G} {ss : Sites tab a b} {rows : List SiteRow}
    {fac : Point→EndRow} (im : SiteImage (fun e => fac e.point) ss rows)
    {v} (m : v∈rows) {i j} (eq : v.ends=some (i,j)) {e} (mem : e∈[i,j]) :
    ∃g : EdgeEquality U W G,SiteEnd.equality g∈a::ss.records ∧ fac g.point=e := by
  induction im with
  | nil => cases m
  | forward v no _ _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · rw [no] at eq;contradiction
    obtain ⟨g,mg,id⟩ := ih m
    exact ⟨g,.tail _ mg,id⟩
  | @reverse f g b ss vs v ends _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans ends))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      exact mem.elim (fun h => ⟨f,List.mem_cons_self,h.symm⟩) (fun h => ⟨g,.tail _ List.mem_cons_self,h.symm⟩)
    obtain ⟨z,mz,id⟩ := ih m
    exact ⟨z,.tail _ mz,id⟩

theorem WindowPlan.Assembled.sites (job : plan.Assembled s oldRows x)
    (live : ent.LiveRows s.heap dir addr plan.pub) (lay : QueueLayout plan post room dir addr oldRows) :
    SiteLayout x post room dir addr := by
  have eq := job.parent
  subst plan
  have off (v) (mv : v∈x.retained) : post.archivePrivate room dir addr x.pub v.addr := by
    unfold PreparedWindow.retained at mv
    simp only [List.mem_append] at mv
    rcases mv with (m|m)|m
    · exact lay.prior v (job.parts ▸ List.mem_append_left _ (List.mem_append_left _ m))
    · exact live.private_ (separate_nodes job.allocation _ (List.mem_map_of_mem (f:=SiteRow.addr) m))
    · exact lay.prior v (job.parts ▸ List.mem_append_right _ m)
  refine ⟨lay.header,?_,?_,?_,lay.domain⟩
  · intro v mv j hit
    rcases hit with rfl|⟨a,b,ends,h⟩
    · exact off _ mv
    have pair (e) (me : e∈[a,b]) : post.archivePrivate room dir addr x.pub e.addr := by
      obtain ⟨g,mg,rfl⟩ := face_member x.full_image mv ends me
      exact (lay.face g mg).1
    exact h.elim (fun id => id.symm ▸ pair _ List.mem_cons_self)
      (fun id => id.symm ▸ pair _ (.tail _ List.mem_cons_self))
  · intro j m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    exact .inl (lay.owner a ma)
  · intro v mv a b ends e me pair mp
    obtain ⟨g,mg,rfl⟩ := face_member x.full_image mv ends me
    exact (lay.face g mg).2 pair mp

theorem PreparedWindow.contents (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s)
    {v} (mv : v∈x.retained) : EqualityIndex.contents s.heap x.loc x.inc v := by
  simp only [PreparedWindow.retained,List.mem_append] at mv
  rcases mv with (m|m)|m
  · exact (x.prior.resident.data v (List.mem_append_left _ (List.mem_append_left _ m))).2
  · exact (x.data v m).2
  · exact (x.prior.resident.data v (List.mem_append_right _ m)).2

theorem WindowPlan.Assembled.droppable (job : plan.Assembled s oldRows x) (q : plan.Queued s oldRows)
    (rows : ent.Boundaries u dir addr x.pub) (lay : QueueLayout plan post room dir addr oldRows)
    (sites : SiteLayout x post room dir addr) :
    Droppable x post room dir addr := by
  have eq := job.parent
  subst plan
  have gone (j) (mj : j∈x.dead) : j∈oldRows.map SiteRow.addr := by
    rw [job.parts,List.map_append,List.map_append]
    exact List.mem_append_left _ (List.mem_append_right _ mj)
  have away (j) (m : j∈x.dead) : post.archivePrivate room dir addr x.pub j := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (gone j m)
    exact lay.prior _ mv
  refine ⟨away,?_,?_,?_⟩
  · intro v mv hit
    exact separate_nodes job.allocation _ (List.mem_map_of_mem (f:=SiteRow.addr) mv)
      (q.prior.resident.directory.links.live (gone _ hit))
  · intro j m hit
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact lay.ownerAway z mz (gone _ hit)
  · have off {c : Cell} (m : c∈post.chain false++post.chain true) (r : Routing u.heap x.loc x.inc c) :
        OffShell x.dead x.loc c := by
      obtain ⟨g,mg⟩ : ∃g,c∈post.chain g := (List.mem_append.mp m).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      obtain ⟨sh,base⟩ := post.public_cell mg
      have rd := (rows.frame.public_ c.addr sh 2).trans (ent.scene.back g c mg)
      have id := Word.ptr.inj (Option.some.inj (r.backlink.symm.trans rd))
      have pub : post.publicRow (x.loc c.point) := by
        rw [id]
        exact .inl (active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem (f:=post.loc)
          (List.mem_map_of_mem (f:=Cell.point) m))))))
      exact ⟨fun hit => (away _ hit).1 sh,fun hit => (away _ hit).1 base,fun hit => (away _ hit).1 pub⟩
    intro v mv i j ends e me ab ma
    have mem := sites.sources v mv i j ends e me ab ma
    have path := x.contents mv i j ends e me ab ma
    exact ⟨off mem.1 path.1,off mem.2 path.2⟩

end DCH.Merger.Physical.PaperReplace
