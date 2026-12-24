module

public import DCH.Merger.Machine.BridgeGapHistory
public import DCH.Merger.Machine.BridgeSpliceTerminals
public import DCH.Merger.Machine.ReplaceGapFrame

/-! A surviving gap keeps its actual four facing shells and both opposite
contact shells. At every other permanent slot the zero mark follows from
the previous atlas, Remove's reciprocal writes and the packet allocation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch Overlay
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}
  {e : Point×Point} {side : Bool} {out inc : Data}
local notation "J" => I.replace d p L

theorem SplicePost.persist_gap (post : SplicePost was t I d p L dir l r A B es xs slots)
    (rows : GapRows I (fun g => cells g A B) e side out inc) (pt : ∀g,(cells g A B).map Cell.point=I.side g)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (ex : exclusive J) (gap : gapPartner I e) (now : gapPartner J e) :
    GapRows J post.chain e side out inc := by
  let S := (I.side side).toFinset
  let T := (I.side (!side)).toFinset
  have own {g c} (m : c∈cells g A B) : c.point∈(I.side g).toFinset := List.mem_toFinset.mpr (pt g ▸ List.mem_map_of_mem m)
  have l : e.1∈S := rows.right ▸ own rows.incomingCells.2.2
  have r : e.2∈T := rows.left ▸ own rows.outgoingCells.2.2
  have sep := gap_owners_split gap l r
  have geom (a b : Point) (ev : BridgeEvent S T e.1 e.2 a b) :
      BridgeEvent ((J).side side).toFinset ((J).side (!side)).toFinset e.1 e.2 a b ∧ a≠p ∧ b≠p := by
    obtain ⟨_,_,lt,last,first⟩ := BridgeEvent.of_separated ev sep
    exact ⟨separated_faces_persist legal gone ex side gap.1 now.1 l r ev sep,
      old_edge_away legal gone gap.1 now.1 ⟨last _ l,lt.le.trans (first _ r)⟩,
      old_edge_away legal gone gap.1 now.1 ⟨(last _ l).trans lt.le,first _ r⟩⟩
  have outGeom := geom _ _ (show BridgeEvent S T e.1 e.2 out.facing.point out.other.point by
    simpa only [rows.left,ite_true] using rows.outgoing.event)
  have inGeom := geom _ _ (show BridgeEvent S T e.1 e.2 inc.other.point inc.facing.point by
    simpa only [rows.right,Bool.false_eq_true,ite_false] using rows.incoming.event)
  have nl : e.1≠p := fun eq => gone ((congrArg (fun a => a∈(J).points) eq).mp (upperVertices_subset _ now.1.1))
  have nr : e.2≠p := fun eq => gone ((congrArg (fun a => a∈(J).points) eq).mp (upperVertices_subset _ now.1.2.1))
  have left := (retainedSide (p:=p) (upperVertices_subset _ gap.1.1) nl ex side).2 (List.mem_toFinset.mp l)
  have right := (retainedSide (p:=p) (upperVertices_subset _ gap.1.2.1) nr ex (!side)).2 (List.mem_toFinset.mp r)
  have adj : Adjacent (upperVertices (((J).side side).toFinset∪((J).side (!side)).toFinset : Finset Point)) e.1 e.2 :=
    (side_union (J) side) ▸ now.1
  exact ⟨rows.left,rows.right,⟨rows.left ▸ List.mem_toFinset.mpr right,rows.left ▸ adj,rows.left ▸ outGeom.1⟩,
    ⟨rows.right ▸ List.mem_toFinset.mpr left,rows.right ▸ adj,rows.right ▸ inGeom.1⟩,
    ⟨post.keep_shell rows.outgoingCells.1 outGeom.2.1,post.keep_shell rows.outgoingCells.2.1 outGeom.2.2,
      post.keep_shell rows.outgoingCells.2.2 (rows.left ▸ nr)⟩,
    ⟨post.keep_shell rows.incomingCells.1 inGeom.2.2,post.keep_shell rows.incomingCells.2.1 inGeom.2.1,
      post.keep_shell rows.incomingCells.2.2 (rows.right ▸ nl)⟩⟩

theorem BridgeEntry.other_marks (ent : BridgeEntry post prior v room)
    (rows : GapRows I (fun g => cells g A B) e side out inc) (pt : ∀g,(cells g A B).map Cell.point=I.side g)
    (ok : I.Legal) (oldGP : GeneralPosition I.points) (oldEx : exclusive I) (gap : gapPartner I e)
    (legal : LegalReplace I d p L) (gp : GeneralPosition (J).points) (ex : exclusive J)
    (stored : (rows.atlas pt ok oldGP oldEx gap).Stored was (locate es) prior)
    (marks : CutMarks was v.heap A B p (pairData e out inc p) prior room)
    {q} (m : q∈(post.chain false++post.chain true).map Cell.point) (f : Bool)
    (off : ∀edge,gapPartner (J) edge → q≠(if f then edge.1 else edge.2)) :
    read v.heap (room q f) 0=some .nil := by
  by_cases was_ : q∈(A++B).map Cell.point
  · rw [marks q was_ f];split
    · rfl
    · rename_i clear
      have other : q≠(if f then e.1 else e.2) := by
        intro same
        by_cases atPivot : p=e.1 ∨ p=e.2
        · exact clear (pair_cleared rows gap atPivot f same prior)
        · exact off e (gap_survives legal gp ex gap (fun h => atPivot (.inl h.symm)) (fun h => atPivot (.inr h.symm))) same
      apply (atlas_slots_at _ stored was_).empty f
      change pairData e out inc q f=none
      cases f <;> simpa [pairData] using other
  · exact (ent.newRooms q m was_).1 f

theorem BridgeEntry.searched_blank (ent : BridgeEntry post prior v room)
    {k : Storage} {job} (run : GapResult ent.gapContext I (J) post.guards.right (resetGuard v.heap post.loc post.guards.right) k job)
    {q} (m : q∈(post.chain false++post.chain true).map Cell.point) (f : Bool)
    (off : ∀edge,gapPartner (J) edge → q≠(if f then edge.1 else edge.2))
    (nil_ : read v.heap (room q f) 0=some .nil) :
    read k (room q f) 0=some .nil := by
  apply Eq.trans ((gap_frame run).2 _ _ ?_)
  · exact (Edit.read_same _ _ _ _ (.inr (show (0 : Fin 9)≠5 by decide))).trans nil_
  intro edge h
  refine ⟨.inl ⟨?_,?_⟩,.inr (by decide)⟩
  · intro eq
    obtain ⟨id,flag⟩ := ent.unique q m edge.1 (post.coord_of_vertex h.1.1) f true eq
    exact off edge h (by simpa only [flag,ite_true,Bool.false_eq_true,ite_false] using id)
  · intro eq
    obtain ⟨id,flag⟩ := ent.unique q m edge.2 (post.coord_of_vertex h.1.2.1) f false eq
    exact off edge h (by simpa only [flag,ite_true,Bool.false_eq_true,ite_false] using id)

end DCH.Merger.Physical.PaperReplace
