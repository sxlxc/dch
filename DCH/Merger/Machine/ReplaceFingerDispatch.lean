module

public import DCH.Merger.Machine.ReplaceProtectedEvents

/-! Use the old public event archive and the source splice to recover
the finite and ray search inputs. No precomputed search tickets or new
ray identities are parameters. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s u : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room}
local notation "ctx_" => ent.scheduledContext old lost
local notation "events_" => EventArchive was I root dir (fun g => cells g A B) (locate es) prior addr old (footprint root l r A B es)

structure BridgeEntry.MarkedDelta (ent : BridgeEntry post prior v room) (s : Mem) (dir : ℕ)
    (addr : Tagged→ℕ) (old : Ray→Option RayRow) (lost born : List Row) : Prop where
  frame : ent.CertificateFrame s dir addr
  delta : AddressedDelta I (J) s lost born (!d)
  located : ∀r∈lost,r.1=addr (atColumn ((J).side (!d)).toFinset r.2)
  stream : Stream s.heap born
  new_ : ∀r∈born,r.1∉v.heap.keys
  support : ∀r∈born,BirthSupport (ent.scheduledContext old lost) s.heap r

theorem BridgeEntry.MarkedDelta.dispatch (input : ent.MarkedDelta s dir addr old lost born) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    (layout : RetirementLayout post prior room)
    (events : events_) (protected_ : ent.ProtectedEvents dir addr)
    (port : s.reg 38=.ptr dir) (cache : RayScan.Directory s.heap dir post.chain) :
    ent.DispatchInput s dir addr old lost born := by
  have fr := input.frame
  have search := fr.search table private_
  have rows := fr.rows protected_ input.new_
  have ray (i) (e) (m : e∈old i) : directed i.2 e∈I.eventSet :=
    (issued_iff table.legal gp ex i.2 e).mpr ⟨i.1,(events.rays.correct i).symm.trans (by rw [show old i=some e from m];rfl)⟩
  have rayFields (i) (e) (m : e∈old i) (f : Fin 9) (mf : f∈[0,1,2,3,7]) :
      read s.heap e.addr f=read was e.addr f := by
    rw [events.rays.names i e m]
    have old_ := ray i e m
    refine (fr.event _ old_ _ ?_).trans ((protected_.event _ old_).2.2.2.2 f)
    by_cases one : f=1
    · exact .inr ⟨ray_not_finite _ _,one⟩
    · exact .inl (by simpa [one] using mf)
  have earlier : Table s.heap dir old := fun i =>
    (fr.directory i).trans ((protected_.directory.2.2.2 _).trans (events.rays.table i))
  have st : Stamped s.heap old := by
    intro i e me
    obtain ⟨w,at_,x,y,den⟩ := events.rays.stamps i e me
    exact ⟨w,at_,(rayFields i e me _ (by decide)).trans x,(rayFields i e me _ (by decide)).trans y,
      (rayFields i e me _ (by decide)).trans den⟩
  have paired (i) (e) (me : e∈old i) : NativePartners.Linked s.heap post.loc I.left.toFinset I.right.toFinset i.2 e.addr (directed i.2 e) := by
    obtain ⟨x,y,edge,mix,span,left,right⟩ := events.rays.partners i e me
    refine ⟨x,y,edge,mix,span,?_⟩
    rw [post.stable x (mem_upperChain.mpr edge.1),post.stable y (mem_upperChain.mpr edge.2.1)]
    exact ⟨(rayFields i e me 2 (by decide)).trans left,(rayFields i e me 3 (by decide)).trans right⟩
  have dirIn : ent.DirectoryInput s dir addr old := by
    refine ⟨search,rows.reservedRows table private_,?_,fun x mx => fr.public_ _ (post.public_handle mx) 5,port,cache,
      earlier,st,events.rays.correct,events.rays.names,?_,paired⟩
    · intro q mq z mz
      exact ent.public_away_old table legal atlas arcs private_ layout (mq.elim (fun h => post.old_handle h)
        (fun h => post.public_handle h)) z mz false
    · intro i e m x g
      rw [events.rays.names i e m]
      exact (protected_.event _ (ray i e m)).2.2.2.1 x g
  have nul := (fr.ports 5 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.2.1
  have zero := (fr.ports 19 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.1
  have finite : SupportSeek.FiniteInput (ctx_) I d p L addr s lost born :=
    ent.finite_input table legal gp ex atlas arcs events.finite
      (retiredLists (J) old (finiteBase (labelled ((J).side (!d)).toFinset lost)) allRays)
      input.delta input.located input.support input.stream nul zero
      ((fr.ports 49 (by decide)).trans (ent.ports 49 (by decide)).symm) search fr.finite_reads
  refine ⟨input.delta,dirIn,rows,finite,fun _ m f _ _ => fr.public_ _ (.inl m) f,
    fun _ m f _ => fr.public_ _ (.inr (.inl m)) f,?_,?_⟩
  · intro i mi
    apply fr.ports
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mi
    rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro q mq fresh g
    have new_ : q∉(A++B).map Cell.point := fun h => fresh (by simpa [Inputs.points,←table.left,←table.right] using h)
    exact (fr.slots _ _ _ (.inr ⟨rfl,by cases g <;> decide⟩)).trans
      (ent.newFinite q (post.coord_of_point mq) new_ _ (by cases g <;> simp [incidentField]))

end DCH.Merger.Physical.PaperReplace
