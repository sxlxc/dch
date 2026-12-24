module

public import DCH.Merger.Machine.ReplaceGapRetire
public import DCH.Merger.Machine.ReplaceContinuation

/-! The ordered public return after the bridge phase has restored incoming
links and released the pivot. This continuation also preserves the index
on every hidden handle. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch
open scoped Classical

variable {was : Storage} {t u z : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
local notation "J" => I.replace d p L

theorem SplicePost.released_report (post : SplicePost was t I d p L dir l r A B es xs slots)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (shown : Doubly was (I.visible.map post.loc))
    {prior : Point→Bool→ℕ} (free : z.heap=eraseAll u.heap (post.retiredRows prior))
    (outside : ∀i∈activeRows dir l r (post.chain false) (post.chain true) post.loc,i∉post.retiredRows prior)
    (fields : ∀i∈activeRows dir l r (post.chain false) (post.chain true) post.loc,∀f : Fin 9,f≠5 → f≠7 → read u.heap i f=read t.heap i f)
    (ports : ∀i : Reg,i∈[1,2,3,5,16,17,19] → z.reg i=t.reg i)
    (routing : Incoming u.heap (J) post.loc) (hidden' : HiddenClear u.heap (J) post.loc) :
    ∃res : CallResult (interface reportProgram).machine.State,
      (interface reportProgram).evaluates (reportProgram.state reportProgram.first z) res ∧ res.output=(I.report (J)).map post.loc ∧
      EntryImage res.state.heap (J) post.loc post.chain ∧ HiddenClear res.state.heap (J) post.loc ∧
      res.time≤reportCost 0+(I.report (J)).length*(emitCost+2+(rowStep.cost+2)) ∧ res.peak≤z.size+(I.report (J)).length ∧
      res.state.heap.keys=z.heap.keys ∧ res.state.heap=applyEdits z.heap (stitch (post.guards.left.getLast?.map post.loc)
        (post.guards.right.head?.map post.loc) ((I.report (J)).map post.loc)) ∧
      ∃regs : Fin 10→Word,Indexed ⟨regs,res.state.heap⟩ (J) dir l r (post.chain false) (post.chain true) post.loc := by
  have rows (i) (mi : i∈activeRows dir l r (post.chain false) (post.chain true) post.loc) (f) : read z.heap i f=read u.heap i f := by
    have no := outside i mi
    simp only [free,FingerTree.Code.read,eraseAll_lookup,no,ite_false]
  have handles (q) (mq : q∈(J).points) := (active_cases (dir:=dir) (l:=l) (r:=r)).mpr
    (.inr (.inr (.inr (List.mem_map_of_mem (f:=post.loc) (post.coord_of_point mq)))))
  have incoming : Incoming z.heap J post.loc := by
    intro q mq;obtain ⟨b,rd,v⟩ := routing q mq
    exact ⟨b,(rows _ (handles _ (upperVertices_subset _ (mem_upperChain.mp mq))) 5).trans rd,v⟩
  have src := SourceFrame.of_preserved (fun i mi f nf ng => (rows i mi f).trans (fields i mi f nf ng))
  have next : (J).visible=post.guards.left++I.report J++post.guards.right :=
    JoinDelete.chain_splice gone legal.union_shrinks (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) post.guards.publicCut
  obtain ⟨rpt,ev,report,entry,tm,pk,keys,_,stitch_,index⟩ := post.finish legal gone shown z src
    ports (by
      intro q m f nf
      have visible : q∈(J).visible := by rw [next];exact (List.mem_append.mp m).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
      have a := handles _ (upperVertices_subset _ (mem_upperChain.mp visible));exact (rows _ a f).trans (fields _ a f
        (by rcases nf with rfl|rfl <;> decide) (by rcases nf with rfl|rfl <;> decide))) incoming
  have clean : HiddenClear rpt.state.heap J post.loc := by
    intro q m hq
    rw [stitch_]
    exact (stitch_frame _ _ _ _ _ 5 (by intro eq;contradiction) (by intro eq;contradiction) (by intro eq;contradiction)).trans ((rows _ (handles q m) 5).trans (hidden' q m hq))
  exact ⟨rpt,ev,report,entry,clean,tm,pk,keys,stitch_,index⟩

end DCH.Merger.Physical.PaperReplace
