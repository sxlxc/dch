module

public import DCH.Merger.Machine.ReplaceEventRelease
public import DCH.Merger.Machine.ReplaceTicketCursor

/-! Run the queue setup from the actual marked-window delta. The output
includes the memory frame for the ordered return and the saved head for
reinstalling the finite index. No list of search jobs is supplied. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc

structure BridgeEntry.DispatchInput (ent : BridgeEntry post prior v room) (s : Mem) (dir : ℕ)
    (addr : Tagged→ℕ) (old : Ray→Option RayRow) (lost born : List Row) : Prop where
  delta : AddressedDelta I (J) s lost born (!d)
  archive : ent.DirectoryInput s dir addr old
  rows : ent.EventRows s dir addr born
  support : SupportSeek.FiniteInput (ent.scheduledContext old lost) I d p L addr s lost born
  source : ∀i∈active,∀f : Fin 9,f≠5 → f≠7 → read s.heap i f=read v.heap i f
  pivot : ∀i∈post.pivotRows,∀f : Fin 9,f≠5 → read s.heap i f=read v.heap i f
  ports : ∀i : Reg,i∈[0,1,2,3,5,16,17,19,49] → s.reg i=t.reg i
  fresh : ∀q∈(J).points,q∉I.points → ∀g,read s.heap (room q false) (incidentField g)=some .nil

variable {s u : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
local notation "W" => ent.scheduledContext old lost

structure BridgeEntry.DispatchInput.Result (arg : ent.DispatchInput s dir addr old lost born)
    (u : Mem) (qs : List Ticket) (now : Ray→Option RayRow) : Prop where
  prep : Prepared (W) I (J) p u
  queue : Scheduled (W) I (J) p u qs
  layout : RepairBatch.Layout (W) I (J) qs
  current : Correct (J) now
  rays : PhysicalRays (W) dir old now u
  requests_ : ∀i,RequestData (W) I (J) p u.heap i old now
  rayLayout : RayScan.Layout (W) I (J) dir now
  between : Between (W) (J) dir qs now
  finite : ∀q∈qs,q.id∈addresses born ∨ ∃g,q.tagged∈remaining I (J) p g ∧ q.id=addr q.tagged
  ray : ∀i,∀e∈now i,e.addr∉s.heap.keys ∨ ∃g,e∈old (g,i.2)
  ticketPrivate : ∀q∈qs,q.id∉active ∧ q.id∉post.retiredRows prior
  rayPrivate : ∀i,∀e∈now i,e.addr∉active ∧ e.addr∉post.retiredRows prior
  reset : ∀x∈(J).points,post.loc x∈u.heap.keys ∧
    read u.heap (post.loc x) 5=read (resetGuard v.heap post.loc post.guards.right) (post.loc x) 5
  source : ∀i∈active,∀f : Fin 9,f≠5 → f≠7 → read u.heap i f=read v.heap i f
  pivot : ∀i∈post.pivotRows,∀f : Fin 9,f≠5 → read u.heap i f=read v.heap i f
  mate : read u.heap (prior p true) 3=read v.heap (prior p true) 3
  live : prior p false∈u.heap.keys
  ports : ∀i : Reg,i∈[0,1,2,3,5,16,17,19,49] → u.reg i=t.reg i
  head_ : u.reg 72=nextAt (FiniteQueue.ids qs) .nil
  index : EndpointIndex.Image u.heap I room addr (I.eventSet \ EventIndex.removeTags I (J) p)
  fresh : ∀q∈(J).points,q∉I.points → ∀g,read u.heap (room q false) (incidentField g)=some .nil
  keys : ∀j∈s.heap.keys,j∈u.heap.keys
  cover : AllocationCover s.heap u.heap now
  size : u.size≤s.size+4
  frame : ∀j∈s.heap.keys,∀f,(j≠dir ∨ ∀i,f≠addressField i) →
    ((∀g z,z∈remaining I (J) p g → j≠addr z) ∨ f∉[2,3,4,5,6]) →
    ((∀q∈I.points,j≠room q false) ∨ f∉[5,6]) → ((∀i,∀e∈lostRay (J) old i,j≠e.addr) ∨ f≠4) →
    ((∀x∈post.guards.right.head?,j≠post.loc x) ∨ f≠5) → read u.heap j f=read s.heap j f

theorem BridgeEntry.DispatchInput.run (arg : ent.DispatchInput s dir addr old lost born) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    (facts : RetirementLayout post prior room) (extra : Reg→Word) :
    ∃(u : Mem) (tmp : Reg→Word) (qs : List Ticket) (now : Ray→Option RayRow),
      (dispatchQueue d).Runs (s.extend extra) (u.extend tmp) (dispatchWork d L.length) (s.size+4) ∧ arg.Result u qs now := by
  obtain ⟨z,tmp,qs,now,entry,size,prep,queue,cur,phys,req,index,apart,between,ray,_,_,reset,finite,keys,cover,frame,regs_⟩ :=
    ent.enter_from_delta table.legal legal gp gp' ex ex' s extra dir addr old arg.delta arg.archive arg.support
  obtain ⟨layout,rayLayout,cross,ticketPrivate,rayPrivate⟩ :=
    arg.rows.write_permissions table legal gp gp' ex ex' private_ facts arg.archive arg.support prep queue cur phys req apart between ray finite
  obtain ⟨save,prep',queue',rays',head_⟩ := save_tickets prep queue phys
  have complete := Routine.seq_runs (low 5) entry ((saveTickets.code 5).bank_runs tmp save)
  have oldRow {j} (m : post.publicRow j) (f : Fin 9) (nf : f≠5) : read z.heap j f=read s.heap j f := by
    obtain ⟨live,ne,_,avoid⟩ := arg.rows.reserved j m
    apply frame j live f (.inl ne) (.inl (fun _ z mz => avoid z (Finset.mem_filter.mp (Finset.mem_inter.mp mz).1).1))
      (.inl (fun q mq => ent.public_away_old table legal atlas arcs private_ facts m q mq false)) (.inl ?_) (.inr nf)
    intro i e me
    have k := (old_lost me).1
    rw [arg.archive.rayId _ _ k]
    exact avoid _ (arg.archive.old_event table.legal gp ex k)
  have slot (x g) (f : Fin 9) (hits : (∀q∈I.points,room x g≠room q false) ∨ f∉[5,6])
      (off : (∀q∈post.guards.right.head?,room x g≠post.loc q) ∨ f≠5) :
      read z.heap (room x g) f=read s.heap (room x g) f := by
    obtain ⟨live,ne⟩ := arg.rows.slots x g
    exact frame _ live _ (.inl ne) (.inl (arg.archive.reservedRows _ (.slot x g)).2.2)
      hits (.inl (fun i e me => arg.archive.rooms _ _ (old_lost me).1 x g)) off
  refine ⟨savedTickets z,tmp,qs,now,complete.mono (by unfold dispatchWork;omega) (max_le le_rfl size),
    prep',queue',layout,cur,rays',req,rayLayout,cross,finite,ray,ticketPrivate,rayPrivate,reset,
    fun i m f nf ng => (oldRow (.inl m) f nf).trans (arg.source i m f nf ng),
    fun i m f nf => (oldRow (.inr (.inl m)) f nf).trans (arg.pivot i m f nf),?_,?_,?_,head_,index,?_,keys,cover,size,frame⟩
  · rw [←ent.carried p facts.pivot]
    exact (slot p true 3 (.inr (by decide)) (.inr (by decide))).trans (arg.archive.frame.pair p (.inl legal.exposed)).2.1
  · rw [←ent.carried p facts.pivot]
    exact keys _ (arg.rows.slots p false).1
  · intro i mi
    refine Eq.trans ?_ (arg.ports i mi)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mi
    rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (savedTickets.reg (by decide)).trans (regs_ _ (by decide))
  · intro q mq fresh g
    refine (slot q false _ (.inl ?_) (.inl ?_)).trans (arg.fresh q mq fresh g)
    · intro x mx eq
      exact fresh ((ent.room_match facts mx mq eq.symm).1 ▸ mx)
    · intro x mx
      have mx' : x∈I.visible := post.guards.publicCut ▸ List.mem_append_right _ (.tail _ (List.mem_of_head? mx))
      exact Ne.symm (ent.public_away facts (post.old_handle mx') mq false)

end DCH.Merger.Physical.PaperReplace
