module

public import DCH.Merger.Machine.ReplaceSearched

/-! Read back every field needed for publication from the end of the
three searches, after the old event rows have been physically freed. -/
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

theorem BridgeEntry.DispatchInput.Result.room_kept (run : arg.Result u qs now)
    (layout : RetirementLayout post prior room) {q} (m : q∈(J).points) (g) : room q g∉drop_ := by
  intro hit
  simp only [discarded,List.mem_append] at hit
  rcases hit with (bank|ret)|lost_
  · exact ent.public_away layout (.inr (.inr bank)) m g rfl
  · exact layout.safe q (post.coord_of_point m) g ret
  · exact (arg.rows.retired_outside layout arg.archive arg.support run.prep lost_).2.2.1 q g rfl

theorem BridgeEntry.DispatchInput.Result.handle_kept (run : arg.Result u qs now) (layout : RetirementLayout post prior room) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    {q} (m : q∈(J).points) : post.loc q∉drop_ := by
  have keep : post.loc q∈active := active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem (post.coord_of_point m)))))
  intro hit
  simp only [discarded,List.mem_append] at hit
  rcases hit with (bank|ret)|lost_
  · exact post.bank_away table _ keep bank
  · exact post.released_rows table atlas arcs private_ _ keep ret
  · exact (arg.rows.retired_outside layout arg.archive arg.support run.prep lost_).1 (.inl keep)

theorem BridgeEntry.DispatchInput.Result.event_kept (run : arg.Result u qs now)
    (layout : RetirementLayout post prior room) {j} (origin : EventOrigin I (J) s addr born j)
    (off : ∀q g,room q g≠j) : j∉drop_ := by
  have pub := arg.rows.away origin
  intro hit
  simp only [discarded,List.mem_append] at hit
  rcases hit with (bank|ret)|lost_
  · exact pub (.inr (.inr bank))
  · exact (ent.outside_retired layout pub off).2 ret
  · have keys := (arg.archive.retired_addresses arg.support run.prep).1
    exact arg.rows.retired_ne arg.support.unique origin (keys ▸ List.mem_toFinset.mpr lost_) rfl

theorem BridgeEntry.DispatchInput.Result.ticket_kept (run : arg.Result u qs now)
    (layout : RetirementLayout post prior room) {q} (m : q∈qs) : q.id∉drop_ :=
  run.event_kept layout (finite_origin (run.finite q m)) (run.queue.valid q m).private_

theorem BridgeEntry.DispatchInput.Result.Drained.read_same (done_ : run.Drained y)
    (ok : (J).Legal) (gp : GeneralPosition (J).points) (dis : exclusive (J))
    (j) (keep : j∉drop_) (f : Fin 9)
    (events : (∀q∈qs,j≠q.id) ∧ (∀i,∀e∈now i,j≠e.addr) ∨ f≠2 ∧ f≠3)
    (rooms : (∀q∈upperVertices (J).points,∀g,j≠room q g) ∨ f≠0 ∧ f≠1 ∧ f≠2)
    (handle : (∀q∈upperVertices (J).points,j≠post.loc q) ∨ f≠5) :
    read y.heap j f=read u.heap j f := by
  obtain ⟨_,_,h₃,_,_,_,fin,ray,last,final⟩ := done_.history
  have read_ : read y.heap j f=read h₃ j f := by simp [final,FingerTree.Code.read,eraseAll_lookup,keep]
  exact read_.trans (batch_frame fin ray last ok gp dis (fun q m => requested_current (run.queue.issued q m)) j f events rooms handle)

theorem BridgeEntry.DispatchInput.Result.Drained.links (done_ : run.Drained y)
    (ok : (J).Legal) (gp : GeneralPosition (J).points) (dis : exclusive (J))
    (layout : RetirementLayout post prior room) : Links y.heap 4 (FiniteQueue.ids qs) .nil := by
  apply run.queue.links.copy
  intro j mj
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mj
  exact done_.read_same ok gp dis _ (run.ticket_kept layout mq) _ (.inr (by decide)) (.inr (by decide)) (.inr (by decide))

theorem BridgeEntry.DispatchInput.Result.Drained.rooms (done_ : run.Drained y)
    (ok : (J).Legal) (gp : GeneralPosition (J).points) (dis : exclusive (J))
    (layout : RetirementLayout post prior room) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    (q) (m : q∈(J).points) : Room y.heap post.loc room q := by
  have oldRoom : Room u.heap post.loc room q := by
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (post.coord_of_point m)
    rcases List.mem_append.mp mc with a|b
    · exact run.prep.scene.slots false c a
    · exact run.prep.scene.slots true c b
  refine ⟨(done_.read_same ok gp dis _ (run.handle_kept layout table atlas arcs private_ m) 7
    (.inr (by decide)) (.inr (by decide)) (.inr (by decide))).trans oldRoom.first,?_,?_⟩
  · have ev := And.intro (fun z mz => (run.queue.valid z mz).private_ q true)
      (fun i e me => run.rayLayout.private_ i e me q true)
    exact (done_.read_same ok gp dis _ (run.room_kept layout m true) 3 (.inl ev) (.inr (by decide)) (.inr (by decide))).trans oldRoom.second
  · intro g
    rw [done_.live]
    exact Finset.mem_sdiff.mpr ⟨oldRoom.resident g,fun hit => run.room_kept layout m g (List.mem_toFinset.mp hit)⟩

theorem BridgeEntry.DispatchInput.Result.Drained.endpoints (done_ : run.Drained y)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    {newAddr : Tagged→ℕ} (stable : ∀z∈I.eventSet \ EventIndex.removeTags I (J) p,newAddr z=addr z) :
    EndpointIndex.Image y.heap (J) room newAddr ((J).eventSet \ requests I (J) p) := by
  have read_ (q) (m : q∈(J).points) (g) :
      read y.heap (room q false) (incidentField g)=read u.heap (room q false) (incidentField g) := by
    apply done_.read_same legal.result gp' ex' _ (run.room_kept layout m false)
      _ (.inr (by cases g <;> decide)) (.inr (by cases g <;> decide)) (.inl ?_)
    exact fun _ mx => Ne.symm (ent.public_away layout (post.public_handle (upperVertices_subset _ mx)) m false)
  exact EndpointIndex.Image.after_splice ok legal gp gp' ex ex' run.index stable (fun q m _ => read_ q m)
    (fun q m fresh g => (read_ q m g).trans (run.fresh q m fresh g))

end DCH.Merger.Physical.PaperReplace
