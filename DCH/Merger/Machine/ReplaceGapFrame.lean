module

public import DCH.Merger.Machine.ReplaceGapSearch

/-! Frame the gap search and bypass reclamation on the live source records.
The four lists contain only allocations from the Remove step; they cannot
alias either old source data or the already-marshalled replacement packet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch
open scoped Classical

variable {was : Storage} {t v u : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}

theorem SplicePost.coord_of_vertex (post : SplicePost was t I d p L dir l r A B es xs slots)
    {q} (m : q∈upperVertices (I.replace d p L).points) : q∈(post.chain false++post.chain true).map Cell.point := by
  obtain ⟨_,_,next⟩ := post.staged
  have owns := upperVertices_subset _ m
  simpa [Inputs.points,←next.left,←next.right,SplicePost.chain] using owns

theorem SplicePost.bank_away (post : SplicePost was t I d p L dir l r A B es xs slots)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) :
    ∀i∈activeRows dir l r (post.chain false) (post.chain true) post.loc,i∉bankIds post.bank := by
  have split {c : Cell} (m : c∈post.chain false++post.chain true) := (List.mem_append.mp m).elim
    (fun h => post.old_or_packet (g:=false) h) (fun h => post.old_or_packet (g:=true) h)
  intro i m bi
  have away := post.bypasses.2.2 _ bi
  rcases active_cases.mp m with root|shell|base|pub
  · exact away (Retained.root_live old root)
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp shell
    exact (split hc).elim (fun prior => away (Retained.read_live (Retained.payload_old old prior).1))
      (fun new_ => (post.packetOutsideBank c new_ _ bi).1 rfl)
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp base
    rcases split hc with prior|new_
    · obtain ⟨_,lk,_,_⟩ := (Retained.payload_old old prior).2;exact away (Finmap.mem_of_lookup_eq_some lk)
    · exact (post.packetOutsideBank c new_ _ bi).2 rfl
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp pub
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    rcases split hc with prior|new_
    · let h := post.allHandles c.point (List.mem_map_of_mem prior)
      apply away;rw [h.1];exact Retained.read_live (old.indexed.refs _ (List.mem_map_of_mem prior)).2.2.1
    · exact (post.freshHandles c new_).2 bi

theorem SourceFrame.of_preserved {h k dir l r A B loc}
    (rows : ∀i∈activeRows dir l r A B loc,∀f : Fin 9,f≠5 → f≠7 → read k i f=read h i f) :
    SourceFrame h k dir l r A B loc := by
  constructor
  · intro i m f hf w rd;exact (rows i (active_cases.mpr (.inl m)) f (by rintro rfl;simp at hf) (by rintro rfl;simp at hf)).trans rd
  · intro c m f hf w rd;exact (rows _ (active_cases.mpr (.inr (.inl (List.mem_map_of_mem m)))) f (by rintro rfl;simp at hf) (by rintro rfl;simp at hf)).trans rd
  · intro c m f hf w rd;exact (rows _ (active_cases.mpr (.inr (.inr (.inl (List.mem_map_of_mem m))))) f (by rintro rfl;simp at hf) (by rintro rfl;simp at hf)).trans rd
  · intro q m f hf w rd;exact (rows _ (active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem m))))) f (by rintro rfl;simp at hf) (by rintro rfl;simp at hf)).trans rd

theorem BridgeEntry.gap_fields (ent : BridgeEntry post prior v room) {k : Storage} {job}
    (out : GapResult ent.gapContext I (I.replace d p L) post.guards.right (resetGuard v.heap post.loc post.guards.right) k job)
    (heap : u.heap=eraseAll k (bankIds post.bank)) {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) :
    ∀i∈activeRows dir l r (post.chain false) (post.chain true) post.loc,∀f : Fin 9,f≠5 → f≠7 → read u.heap i f=read t.heap i f := by
  intro i mi f five seven
  have clear : read u.heap i f=read k i f := by simp [heap,FingerTree.Code.read,eraseAll_lookup,post.bank_away old i mi]
  refine clear.trans (((gap_frame out).2 i f ?_).trans ((Edit.read_same _ _ _ _ (.inr five)).trans (ent.active i mi f seven)))
  intro e g
  exact ⟨.inl ⟨fun h => ent.private_ _ (post.coord_of_vertex g.1.1) true ((show i=room e.1 true from h) ▸ mi),
    fun h => ent.private_ _ (post.coord_of_vertex g.1.2.1) false ((show i=room e.2 false from h) ▸ mi)⟩,.inr five⟩

end DCH.Merger.Physical.PaperReplace
