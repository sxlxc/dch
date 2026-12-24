module

public import DCH.Merger.Machine.ReplaceSiteLayout

/-! Restore the archive on the actual return state. The incidence
cache is restricted to current points. Private endpoints keep their
columns and the real source shells supply all payloads and backlinks. -/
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
local notation "frame_" => SharedFrame post k.heap h room dir addr dest born x.pub
local notation "pass_" => Committed I (I.replace d p L) d (withoutSites s k x.dead) k x.P x.prev x.stamps x.pub lost born

private theorem preserve_pairs {α β : Type} {xs : List α} {ys : List β} {srcRel dstRel : α→β→Prop}
    (st : xs.Forall₂ srcRel ys)
    (move : ∀a∈xs,∀b∈ys,srcRel a b → dstRel a b) : xs.Forall₂ dstRel ys := by
  induction st with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons (move _ List.mem_cons_self _ List.mem_cons_self first)
      (ih (fun a ma b mb => move _ (.tail _ ma) _ (.tail _ mb)))

theorem SiteLayout.links (sites : SiteLayout x post room dir addr) (pass : pass_) (frame : frame_)
    (links : EqualityIndex.Stream k.heap x.retained) : EqualityIndex.Stream h x.retained := by
  have face (j : EndRow) (off : post.archivePrivate room dir addr x.pub j.addr)
      (st : j.Stored k.heap) : j.Stored h := by
    obtain ⟨b,pos,num,den⟩ := st.column
    have same := (frame.private_ _ (pass.isolated off) (Retained.read_live num)).2.1
    exact ⟨⟨b,pos,(same 0).trans num,(same 7).trans den⟩,fun g => (same _).trans (st.shells g)⟩
  have transfer (vs) (sub : ∀v∈vs,v∈x.retained) (st : EqualityIndex.Stream k.heap vs) :
      EqualityIndex.Stream h vs := by
    induction vs with
    | nil => trivial
    | cons v vs ih =>
      have off := sites.rows v (sub _ List.mem_cons_self)
      have same := (frame.private_ v.addr (pass.isolated (off _ (.inl rfl))) (Retained.read_live st.1.1)).2.1
      refine ⟨⟨(same _).trans st.1.1,(same _).trans st.1.2.1,?_⟩,ih (fun _ m => sub _ (.tail _ m)) st.2⟩
      intro a b eq
      obtain ⟨link,one,two⟩ := st.1.2.2 a b eq
      exact ⟨(same _).trans link,face a (off _ (.inr ⟨a,b,eq,.inl rfl⟩)) one,
        face b (off _ (.inr ⟨a,b,eq,.inr rfl⟩)) two⟩
  exact transfer _ (fun _ => id) links

theorem SiteLayout.names (sites : SiteLayout x post room dir addr) (pass : pass_) (frame : frame_)
    {ids} (names : Keys k.heap keys_ ids) : Keys h keys_ ids := by
  refine preserve_pairs names ?_
  intro j mj i _ link
  rcases sites.owners j mj with off|⟨q,m,rfl⟩
  · exact ((frame.private_ _ (pass.isolated off) (Retained.read_live link)).2.1 8).trans link
  · exact (frame.slots q m 8 (by decide)).trans link

theorem SiteLayout.markers (sites : SiteLayout x post room dir addr) (pass : pass_) (frame : frame_)
    (legal : LegalReplace I d p L) (gp : GeneralPosition (J).points) (ex : exclusive (J))
    (ms : Marks k.heap x.P x.pub (after_.records.map ownerKey) x.retained) :
    Marks h x.P x.pub (after_.records.map ownerKey) x.retained := by
  refine preserve_pairs ms ?_
  intro key mk row m old_
  have priv := pass.isolated (sites.rows _ m _ (.inl rfl))
  have same := (frame.private_ _ priv (Retained.read_live old_.publicId)).2.1
  have tag (q) (mq : q∈crossingOf key) :
      Column h ((x.pub q).addr,(x.pub q).column) ∧ RefAt h (x.pub q).addr := by
    obtain ⟨id,copy⟩ := frame.event _ (x.crossing legal gp ex mk mq)
    have eq : (x.pub q).addr=dest (finiteTag q) := id
    rw [←eq] at copy
    rw [x.pubCols]
    exact copy (by simpa only [x.pubCols,finiteTag] using (old_.crossing _ mq).2) (old_.next _ mq)
  exact ⟨old_.sitePrivate,(same _).trans old_.publicId,fun q mq => ⟨(old_.crossing q mq).1,(tag q mq).1⟩,
    fun q mq => (tag q mq).2⟩

def PreparedWindow.stored (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s) (h : Storage)
    (loc : Point→ℕ) (room : Point→Bool→ℕ) :=
  MarkedSites h x.nextFaces x.pub x.owner after_ x.start x.retained x.P {q | q∈(J).points} loc (fun q => room q true) d

theorem SiteLayout.restore (sites : SiteLayout x post room dir addr) (pass : pass_) (frame : frame_)
    (legal : LegalReplace I d p L) (gp : GeneralPosition (J).points) (ex : exclusive (J))
    (site : x.current k.heap) : x.stored h post.loc room := by
  have s := site.resident
  have header := (frame.private_ _ (pass.isolated sites.header) (Retained.read_live site.header)).2.1
  refine ⟨⟨s.image,⟨sites.names pass frame s.directory.names,(header _).trans s.directory.initial,
    sites.links pass frame s.directory.links⟩,s.unique,?_,?_⟩,(header _).trans site.header,
    sites.markers pass frame legal gp ex site.marks⟩
  · intro v mv
    refine ⟨(s.data v mv).1,?_⟩
    intro a b eq end_ me pair mp
    obtain ⟨one,two⟩ := sites.sources v mv a b eq end_ me pair mp
    exact ⟨frame.paths _ one,frame.paths _ two⟩
  · intro q mq g
    obtain ⟨m,eq⟩ := sites.domain q mq
    have old_ := s.incidence q m g
    rw [eq] at old_
    have same := frame.slots q mq (field d g) (by cases d <;> cases g <;> decide)
    exact ⟨fun i used => same.trans (old_.1 i used),fun no => same.trans (old_.2 no)⟩

end DCH.Merger.Physical.PaperReplace
