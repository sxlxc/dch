module

public import DCH.Merger.Machine.ReplaceRestoreSites

/-! Combine the amortized bound with the successor archive on the
same final heap. It retains the directory, the site markers and the
incidence cache for the edited direction. -/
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

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {rv' : Opposite (K:=K) nextTab after_.bands}
  {entry phaseWork csp : ℕ}

local notation "nextSrc" => fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true)

structure ArchiveReturn (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s)
    (post : SplicePost was t I d p L root l r A B es xs slots)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (h : Storage) : Prop where
  site : x.stored h post.loc room
  layout : SiteLayout x post room dir addr
  addresses : ∃ (es' : List Item) (dest : Tagged→ℕ) (now : Ray→Option RayRow)
      (next : Atlas (J) (fun g => SharedHandle.Creation.cells g (post.chain false) (post.chain true))),
    BridgeImage h (J) root l r (post.chain false) (post.chain true) es' room dir dest now next ∧
    (∀q∈(J).points,locate es' q=post.loc q) ∧
    (∀a∈I.eventSet,a∈(J).eventSet → dest a=addr a) ∧
    (∀a∈finiteTags (J),(x.pub a.point).addr=dest a) ∧
    (∀j,post.archivePrivate room dir addr x.pub j → j∈s.heap.keys → j∉x.dead →
      j∈h.keys ∧ j∉footprint root l r (post.chain false) (post.chain true) es' ∧
      ∀a∈(J).eventSet,j≠dest a) ∧
    ∃(k : Mem) (lost born : List Row),
      Committed I (J) d (withoutSites s k x.dead) k x.P x.prev x.stamps x.pub lost born ∧
      SharedFrame post k.heap h room dir addr dest born x.pub
  retained : h.keys.card+I.eventSet.card+5+(bankIds post.bank).length+
    (finiteTags (J) \ finiteTags I).card+patch.old.localPart.live.records.length=s.size+(J).eventSet.card

theorem Published.restore {x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s} {h}
    (published : Published x ent dir addr old h)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (sites : SiteLayout x post room dir addr) :
    ArchiveReturn x post room dir addr h := by
  obtain ⟨k,lost,born,current,rows,pass,⟨input,ret⟩,space⟩ := published.trace
  obtain ⟨es',dest,now,next,rep',agree,ids,frame⟩ :=
    ret.shared rep legal gone gp gp' ex ex' packet marks rows pass
  refine ⟨sites.restore pass frame legal gp' ex' current,sites,
    ⟨es',dest,now,next,rep',agree,ids,fun a m => (frame.event _ m).1,?_,k,lost,born,pass,frame⟩,?_⟩
  · intro j private_ live miss
    have remains : j∈k.heap.keys := by
      rw [pass.keys,withoutSites,eraseAll_keys]
      exact Finset.mem_sdiff.mpr ⟨live,fun a => miss (List.mem_toFinset.mp a)⟩
    obtain ⟨seen,_,off⟩ := frame.private_ j (pass.isolated private_) remains
    refine ⟨seen,?_,off⟩
    obtain ⟨_,tab⟩ := rep'.ready
    have names (q) (m : q∈(post.chain false++post.chain true).map Cell.point) : locate es' q=post.loc q := by
      rw [List.map_append,tab.left,tab.right] at m
      exact agree q (by simpa only [Inputs.points,Finset.mem_union,List.mem_toFinset,List.mem_append] using m)
    exact fun hit => private_.1 (.inl (footprint_in_active tab names hit))
  · rw [←pass.delta.freshLabels,List.toFinset_card_of_nodup pass.delta.freshOnce]
    simpa only [labelled,List.length_map] using space

theorem PreparedWindow.return_archive (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s)
    (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (rows : ent.Boundaries s dir addr x.pub) (layout : ent.CommitLayout dir addr x.P x.prev x.stamps)
    (safe : Droppable x post room dir addr)
    (sites : SiteLayout x post room dir addr)
    (bill : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv rv' entry phaseWork csp)
    (scale previous : ℕ)
    (inner : Reg→Word) (outer : Fin (R+R)→Word) (Q : Routine Width F) (base : WorkingStore) {work peak}
    (prefix_ : Q.Runs base ((s.extend inner).extend outer) work peak)
    (bounded : previous+work≤scale*prefixVolume entry phaseWork patch.old.localPart.live.records.length
      patch.window.live.records.length L.length) :
    let program := appendPublication d Q
    ∃res loc, PublicReturn post room dir addr program base res loc ∧ ArchiveReturn x post room dir addr res.state.heap ∧
      previous+res.time+replacementPotential (J) d after_.selected (rv'.selections.image PointCertificate.origin)
        after_.energy rv'.energy csp scale≤
      replacementPotential I d whole.selected (rv.selections.image PointCertificate.origin) whole.energy rv.energy csp scale+
        replacementConstant csp scale*(1+L.length+res.output.length) ∧
      res.peak≤max (max peak (s.size+patch.old.localPart.live.records.length+patch.window.live.records.length))
        (s.size+4+res.output.length) := by
  obtain ⟨res,loc,out,published,time,height⟩ := x.amortized rep legal gone gp gp' ex ex' packet marks rows layout safe
    bill scale previous inner outer Q base prefix_ bounded
  exact ⟨res,loc,out,published.restore rep legal gone gp gp' ex ex' packet marks sites,time,height⟩

end DCH.Merger.Physical.PaperReplace
