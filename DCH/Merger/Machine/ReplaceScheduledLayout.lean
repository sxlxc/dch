module

public import DCH.Merger.Machine.ReplaceEventRows

/-! Derive the write permissions for the finite queue and the four ray
searches from the actual allocation history, source splice and index.
These proofs are independent of which side of the merger was edited. -/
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

variable {s u : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
local notation "W" => ent.scheduledContext old lost

private theorem payload_not_five {c j f} (field : PayloadField c j f) : f≠5 := by
  rcases field with ⟨_,rfl⟩|⟨_,rfl|rfl⟩ <;> decide

theorem BridgeEntry.read_set (ent : BridgeEntry post prior v room) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    {j f} (m : (ent.scheduledContext old lost).Reads I j f) :
    (post.publicRow j ∨ j∈(ent.scheduledContext old lost).retiredIds) ∧ f≠5 := by
  have oldPay {q} (m : q∈I.visible) (pay : PayloadField (ent.oldCell q) j f) :=
    And.intro (Or.inl (b:=j∈(ent.scheduledContext old lost).retiredIds) (ent.public_payload table private_ m pay)) (payload_not_five pay)
  rcases m with ⟨g,h,k⟩|⟨g,b,h,k⟩|⟨h,k⟩|⟨c,h,pay⟩|⟨c,h,pay⟩|⟨q,h,pay⟩
  · exact ⟨.inl (post.public_source (g:=g) h),by rintro rfl;simp at k⟩
  · exact ⟨.inl (post.public_bypass (g:=g) (f:=b) h),by rintro rfl;simp at k⟩
  · refine ⟨.inr h,?_⟩
    change f=2 ∨ f=3 ∨ f=4 at k
    rcases k with rfl|rfl|rfl <;> decide
  · obtain ⟨q,m,rfl⟩ := Option.mem_map.mp h
    exact oldPay (q:=q) (post.guards.publicCut ▸ List.mem_append_left _ (List.mem_of_getLast? m)) pay
  · obtain ⟨q,m,rfl⟩ := Option.mem_map.mp h
    exact oldPay (q:=q) (post.guards.publicCut ▸ List.mem_append_right _ (.tail _ (List.mem_of_head? m))) pay
  · exact oldPay h pay

theorem BridgeEntry.EventRows.core (rows : ent.EventRows s dir addr born) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    (layout : RetirementLayout post prior room) (unique : Set.InjOn addr I.eventSet)
    (retired : (W).retiredIds.toFinset=(I.eventSet \ (J).eventSet).image addr)
    {i} (origin : EventOrigin I (J) s addr born i) (j f) (m : (W).Reads I j f) : Outside (W) (J) i j f := by
  obtain ⟨h,no5⟩ := ent.read_set table private_ m
  rcases h with pub|gone
  · exact ⟨.inl (fun eq => rows.away origin (eq ▸ pub)),.inr (fun _ mx => ent.public_away layout pub (upperVertices_subset _ mx)),.inl no5⟩
  · have key : j∈(I.eventSet \ (J).eventSet).image addr := retired ▸ List.mem_toFinset.mpr gone
    refine ⟨.inl (rows.retired_ne unique origin key),.inr ?_,.inl no5⟩
    obtain ⟨z,mz,rfl⟩ := Finset.mem_image.mp key
    exact fun x _ g => Ne.symm ((rows.events z (Finset.mem_sdiff.mp mz).1).2.2 x g)

theorem BridgeEntry.EventRows.directory (rows : ent.EventRows s dir addr born) {i} (ne : i≠dir) (f) :
    Outside (W) (J) i dir f :=
  ⟨.inl ne.symm,.inr (fun x _ g => Ne.symm (rows.slots x g).2),
   .inr (fun _ mx => Ne.symm (rows.reserved _ (post.public_handle (upperVertices_subset _ mx))).2.1)⟩

theorem BridgeEntry.EventRows.later (rows : ent.EventRows s dir addr born)
    (layout : RetirementLayout post prior room) {b : Ticket} (valid : TicketAt (W) (J) b u.heap)
    (origin : EventOrigin I (J) s addr born b.id) {i} (first : EventOrigin I (J) s addr born i)
    (diff : i≠b.id) (j f) (m : TicketReads b j f) : Outside (W) (J) i j f := by
  rcases m with ⟨rfl,_⟩|⟨k,pay⟩
  · exact ⟨.inl diff.symm,.inr (fun x _ g => Ne.symm (valid.private_ x g)),
      .inr (fun x mx eq => rows.away origin (eq ▸ post.public_handle (upperVertices_subset _ mx)))⟩
  · have member : ∃g,b.proposal.cells k∈post.chain g := by
      fin_cases k <;> first
      | exact ⟨false,valid.source.left.members.1⟩
      | exact ⟨false,valid.source.left.members.2⟩
      | exact ⟨true,valid.source.right.members.1⟩
      | exact ⟨true,valid.source.right.members.2⟩
    obtain ⟨g,mem⟩ := member
    have pub : post.publicRow j := by
      rcases pay with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact (post.public_cell mem).1
      · exact (post.public_cell mem).2
    exact ⟨.inl (fun eq => rows.away first (eq ▸ pub)),.inr (fun _ mx => ent.public_away layout pub (upperVertices_subset _ mx)),.inl (payload_not_five pay)⟩

local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc

theorem BridgeEntry.EventRows.write_permissions (rows : ent.EventRows s dir addr born) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    (layout : RetirementLayout post prior room) (a : ent.DirectoryInput s dir addr old)
    (support : SupportSeek.FiniteInput (W) I d p L addr s lost born)
    (prep : Prepared (W) I (J) p u) (queued : Scheduled (W) I (J) p u qs)
    (current : Correct (J) now) (phys : PhysicalRays (W) dir old now u)
    (req : ∀i,RequestData (W) I (J) p u.heap i old now)
    (apart : ∀i j,i≠j → ∀e∈now i,∀b∈now j,e.addr≠b.addr)
    (between : ∀q∈qs,∀i,∀e∈now i,e.addr≠q.id)
    (ray : ∀i,∀e∈now i,e.addr∉s.heap.keys ∨ ∃g,e∈old (g,i.2))
    (finite : ∀q∈qs,q.id∈addresses born ∨ ∃g,q.tagged∈remaining I (J) p g ∧ q.id=addr q.tagged) :
    RepairBatch.Layout (W) I (J) qs ∧ RayScan.Layout (W) I (J) dir now ∧ Between (W) (J) dir qs now ∧
    (∀q∈qs,q.id∉active ∧ q.id∉post.retiredRows prior) ∧
    (∀i,∀e∈now i,e.addr∉active ∧ e.addr∉post.retiredRows prior) := by
  have retired := (a.retired_addresses support prep).1
  have fo (q) (mq : q∈qs) : EventOrigin I (J) s addr born q.id := finite_origin (finite q mq)
  have ro (i) (e) (me : e∈now i) : EventOrigin I (J) s addr born e.addr :=
    a.ray_origin table.legal legal gp gp' ex ex' current me (ray i e me)
  have alias_ (x) (mx : x∈upperVertices I.points) (y) (my : y∈upperVertices (J).points) (f g) (eq : room x f=room y g) :=
    ent.room_match layout (upperVertices_subset _ mx) (upperVertices_subset _ my) eq
  refine ⟨⟨fun q mq => rows.core table private_ layout support.unique retired (fo q mq),?_,alias_⟩,
    ⟨fun i e me => rows.core table private_ layout support.unique retired (ro i e me),?_,apart,
      fun i e me => (req i).private_ e me,alias_⟩,⟨?_,between⟩,?_,?_⟩
  · intro a ma b mb ne
    exact rows.later layout (queued.valid b mb) (fo b mb) (fo a ma) ne
  · intro i e me
    exact rows.directory (row_ne_dir phys.cache (phys.stored i e me))
  · intro q mq
    exact rows.directory (Column.ne_directory (queued.valid q mq).column phys.cache)
  · intro q mq
    exact ent.outside_retired layout (rows.away (fo q mq)) (queued.valid q mq).private_
  · intro i e me
    exact ent.outside_retired layout (rows.away (ro i e me)) ((req i).private_ e me)

end DCH.Merger.Physical.PaperReplace
