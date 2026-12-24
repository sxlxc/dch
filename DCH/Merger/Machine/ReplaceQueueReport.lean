module

public import DCH.Merger.Machine.ReplacePublishQueue

/-! Publish the ordered locator list after the endpoint-index replay.
Only the new visible handles and their two guards may be written by
the stitching code. In particular both incidence fields survive. -/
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

variable {s u y z : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
  {arg : ent.DispatchInput s dir addr old lost born} {run : arg.Result u qs now}
  {done_ : run.Drained y} {dest : Tagged→ℕ} {published : done_.Reindexed z dest}
local notation "ctx_" => ent.scheduledContext old lost
local notation "drop_" => discarded post prior (Context.retiredIds ctx_)
local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc

def SplicePost.edits (post : SplicePost was t I d p L root l r A B es xs slots) :=
  stitch (post.guards.left.getLast?.map post.loc) (post.guards.right.head?.map post.loc) ((I.report (J)).map post.loc)

theorem SplicePost.edit_frame (post : SplicePost was t I d p L root l r A B es xs slots)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (h : Storage) (j) (f : Fin 9)
    (safe : (∀q∈(J).visible,j≠post.loc q) ∨ f∉[1,2,6]) : read (applyEdits h post.edits) j f=read h j f := by
  have next : (J).visible=post.guards.left++I.report (J)++post.guards.right :=
    JoinDelete.chain_splice gone legal.union_shrinks (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) post.guards.publicCut
  rcases safe with avoid|nf
  · have no : j∉(I.report (J)).map post.loc := by
      intro m
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
      exact avoid q (List.mem_filter.mp mq).1 rfl
    apply stitch_frame
    · intro _ m
      rcases List.mem_append.mp m with m|m
      · exact no m
      obtain ⟨q,mq,rfl⟩ := Option.mem_map.mp (Option.mem_toList.mp m)
      exact avoid q (next ▸ List.mem_append_right _ (List.mem_of_head? mq)) rfl
    · intro _ m
      rcases List.mem_append.mp m with m|m
      · obtain ⟨q,mq,rfl⟩ := Option.mem_map.mp (Option.mem_toList.mp m)
        exact avoid q (next ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getLast? mq))) rfl
      exact no m
    · exact fun _ => no
  · apply stitch_frame <;> rintro rfl <;> simp at nf

structure BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned (published : done_.Reindexed z dest)
    (h : Storage) : Prop where
  entry : EntryImage h (J) post.loc post.chain
  hidden : HiddenClear h (J) post.loc
  indexed : ∃regs : Fin 10→Word,Indexed ⟨regs,h⟩ (J) root l r (post.chain false) (post.chain true) post.loc
  index : EndpointIndex.Image h (J) room dest (J).eventSet
  keys : h.keys=z.heap.keys
  exact_ : h=applyEdits z.heap post.edits
  roomFrame : ∀q∈(J).points,∀g f,read h (room q g) f=read z.heap (room q g) f

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.report (published : done_.Reindexed z dest)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (layout : RetirementLayout post prior room) (shown : Doubly was (I.visible.map post.loc)) :
    ∃res : CallResult (interface reportProgram).machine.State,
      (interface reportProgram).evaluates (reportProgram.state reportProgram.first z) res ∧
      res.output=(I.report (J)).map post.loc ∧ published.Returned res.state.heap ∧
      res.time≤reportCost 0+(I.report (J)).length*(emitCost+2+(rowStep.cost+2)) ∧ res.peak≤z.size+(I.report (J)).length := by
  have same (i) (mi : i∈active) (f) : read z.heap i f=read y.heap i f :=
    published.frame _ _ (.inl (fun q m eq => ent.private_ q (post.coord_of_vertex m) false (eq ▸ mi)))
  have field (i) (mi : i∈active) (f : Fin 9) (nf : f≠5) (ng : f≠7) : read z.heap i f=read t.heap i f :=
    (same i mi f).trans (done_.fields i mi f nf ng)
  have pub (q) (mq : q∈(J).points) : post.loc q∈active :=
    active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem (post.coord_of_point mq)))))
  have routing : Incoming z.heap (J) post.loc := by
    intro q m
    obtain ⟨a,rd,h⟩ := done_.incoming q m
    exact ⟨a,(same _ (pub _ (upperVertices_subset _ (mem_upperChain.mp m))) _).trans rd,h⟩
  have ports (i : Reg) (mi : i∈[1,2,3,5,16,17,19]) : z.reg i=t.reg i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mi
    rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (published.ports _ (by decide)).trans ((done_.ports _ (by decide)).trans (run.ports _ (by decide)))
  have next : (J).visible=post.guards.left++I.report (J)++post.guards.right :=
    JoinDelete.chain_splice gone legal.union_shrinks (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) post.guards.publicCut
  have outside (q) (m : q∈post.guards.left++post.guards.right) (f : Fin 9) (nf : f=1 ∨ f=6) :
      read z.heap (post.loc q) f=read t.heap (post.loc q) f := by
    have now_ : q∈(J).visible := by
      rw [next]
      exact (List.mem_append.mp m).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
    exact field _ (pub _ (upperVertices_subset _ (mem_upperChain.mp now_))) _ (by rcases nf with rfl|rfl <;> decide)
      (by rcases nf with rfl|rfl <;> decide)
  obtain ⟨res,ev,out,entry,tm,pk,keys,_,heap,indexed⟩ :=
    post.finish legal gone shown z (SourceFrame.of_preserved field) ports outside routing
  have rooms (q) (m : q∈(J).points) (g f) : read res.state.heap (room q g) f=read z.heap (room q g) f := by
    rw [heap]
    exact post.edit_frame legal gone _ _ _ (.inl (fun x mx => Ne.symm (ent.public_away layout
      (post.public_handle (upperVertices_subset _ (mem_upperChain.mp mx))) m g)))
  refine ⟨res,ev,out,⟨entry,?_,indexed,published.index.frame (fun q m g => rooms q m false (incidentField g)),keys,heap,rooms⟩,tm,pk⟩
  intro q m n
  rw [heap]
  exact (post.edit_frame legal gone z.heap _ 5 (.inr (by decide))).trans ((same _ (pub q m) _).trans (done_.clear q m n))

end DCH.Merger.Physical.PaperReplace
