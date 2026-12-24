module

public import DCH.Merger.Machine.ReplaceNextEvents

/-! Reinstall both finite incident slots by replaying the saved ticket
list once. The partner pointers, list head and links all come from this
same Replace execution. The write frame singles out fields 5 and 6 of
the incoming rooms of current vertices. -/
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

variable {s u y : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
  {arg : ent.DispatchInput s dir addr old lost born} {run : arg.Result u qs now}
local notation "ctx_" => ent.scheduledContext old lost
local notation "drop_" => discarded post prior (Context.retiredIds ctx_)
local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc

def restoreTickets : Code := assign (.copy 72 36)
def publishQueue : Routine R F := .seq 5 (restoreTickets.code 5) (EndpointIndex.program true 4)

def indexStep := (EndpointIndex.advance true 4).cost+2
def indexWork (n : ℕ) := FiniteQueue.mark.cost+4+indexStep*n

theorem BridgeEntry.DispatchInput.Result.ticket_count (run : arg.Result u qs now)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) : qs.length≤2*L.length+20 := by
  have sub : (qs.map Ticket.tagged).toFinset⊆requests I (J) p := by
    intro z m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact run.queue.issued q mq
  have bound := (Finset.card_le_card sub).trans (EventIndex.replacement_delta ok legal gp gp' ex ex').2.1
  rw [List.toFinset_card_of_nodup run.queue.tags,List.length_map] at bound
  exact bound

structure BridgeEntry.DispatchInput.Result.Drained.Reindexed (done_ : run.Drained y)
    (z : Mem) (dest : Tagged→ℕ) : Prop where
  next : NextEvents I (J) addr qs now dest
  index : EndpointIndex.Image z.heap (J) room dest (J).eventSet
  keys : z.heap.keys=y.heap.keys
  frame : ∀j f,((∀q∈upperVertices (J).points,j≠room q false) ∨ f∉[5,6]) → read z.heap j f=read y.heap j f
  ports : ∀k : Reg,k∉[36,37,68,69] → z.reg k=y.reg k

theorem BridgeEntry.DispatchInput.Result.Drained.publish (done_ : run.Drained y) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es) :
    ∃(z : Mem) (dest : Tagged→ℕ),publishQueue.Runs y z (indexWork qs.length) y.size ∧ done_.Reindexed z dest := by
  obtain ⟨dest,ids⟩ := run.next_events table.legal legal gp gp' ex ex'
  have kept := EventIndex.untouched_sets I (J) p
  have stable (z) (m : z∈I.eventSet \ EventIndex.removeTags I (J) p) :=
    ids.common z (Finset.mem_sdiff.mp m).1 (Finset.mem_sdiff.mp (kept ▸ m)).1
  have index := done_.endpoints table.legal legal gp gp' ex ex' layout stable
  have rooms (q) (m : q∈upperVertices (J).points) :=
    done_.rooms legal.result gp' ex' layout table atlas arcs private_ q (upperVertices_subset _ m)
  have inj : Set.InjOn (fun q => room q false) (J).points := fun q m z n eq =>
    (ent.unique q (post.coord_of_point m) z (post.coord_of_point n) false false eq).1
  have links := done_.links legal.result gp' ex' layout
  have pairs := done_.partners legal.result gp' ex' layout
  let a := y.put 36 (y.reg 72)
  have copy : restoreTickets.exec y=some a := rfl
  have head_ : a.reg 36=nextAt (FiniteQueue.ids qs) .nil := (done_.ports _ (by decide)).trans run.head_
  have zero : a.reg 19=.scalar 0 := (done_.ports _ (by decide)).trans run.prep.words.2.2.2.2.2
  have nul : a.reg 5=.nil := (done_.ports _ (by decide)).trans run.prep.words.2.2.2.2.1
  obtain ⟨z,walk,exact_,heap,reg⟩ := EndpointIndex.publish_scheduled run.queue a dest legal.result gp' ex' inj index
    ids.finite pairs rooms links nul zero head_
  have all_ := Routine.seq_runs 5 (Script.sound _ 5 copy).1 walk
  have cost : 1+1+(FiniteQueue.mark.cost+1+(((EndpointIndex.advance true 4).cost+2)*qs.length+1)) ≤ indexWork qs.length := by
    unfold indexWork indexStep;omega
  refine ⟨z,dest,all_.mono cost (max_le le_rfl le_rfl),ids,exact_,?_,?_,?_⟩
  · rw [heap,EndpointIndex.fold_keys];rfl
  · intro j f safe
    rw [heap]
    let es' := EndpointIndex.Entries (J) post.loc room dest (qs.map Ticket.tagged)
    have ends {e} (m : e∈es') : ∃x∈upperVertices (J).points,∃z∈upperVertices (J).points,
        e.outgoing=room x false ∧ e.incoming=room z false := by
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mz
      have edge := RequestQueue.partner_spec legal.result gp' ex' (requested_current (run.queue.issued q mq))
      exact ⟨_,edge.1.1,_,edge.1.2.1,rfl,rfl⟩
    change read (es'.foldl (EndpointIndex.paint true) y.heap) j f=_
    apply EndpointIndex.fold_miss
    · intro e me
      obtain ⟨x,mx,b,mb,hx,hb⟩ := ends me
      exact ⟨hx ▸ (rooms x mx).resident false,hb ▸ (rooms b mb).resident false⟩
    · intro e me hit
      obtain ⟨x,mx,b,mb,hx,hb⟩ := ends me
      rcases hit with ⟨hit,rfl⟩|⟨hit,rfl⟩
      · exact safe.elim (fun off => off x mx (hit.trans hx)) (fun n => n (by decide))
      · exact safe.elim (fun off => off b mb (hit.trans hb)) (fun n => n (by decide))
  · intro k mk
    have ne : k≠36 := fun eq => mk (eq ▸ List.mem_cons_self)
    exact (reg k mk).trans (Function.update_of_ne ne ..)

end DCH.Merger.Physical.PaperReplace
