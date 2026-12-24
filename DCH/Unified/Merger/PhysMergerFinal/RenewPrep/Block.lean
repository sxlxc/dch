module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Detach

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Split)
open SymbolicCreate MergerBands CertRefine

structure Block (j : Fin 10) (h : Heap) (w : Word) (n : ℕ) : Prop where
  data : ∃ ids, h.keys = ids.toFinset ∧ ids.Nodup ∧ ids.length = n ∧ Spine j h w ids

theorem Block.count {j h w n} (b : Block j h w n) : h.keys.card = n := by
  obtain ⟨ids,keys,nd,len,_⟩ := b.data
  rw [keys,List.toFinset_card_of_nodup nd,len]

theorem Block.cons {a b : Heap} {heads : CertRefine.Row} {i j : Fin 10} {ls : List Slot}
    {n : ℕ} (x : Block j a (heads i) n) (sep : a.Disjoint b) (y : Blocks heads ls b) :
    Blocks heads ((i,j)::ls) (a ∪ b) := by
  obtain ⟨_,k,nd,_,path⟩ := x.data
  exact .cons sep k nd path y

theorem Tape.asPoints {f h : Heap} {w : Word} {ps : List Payload} {vs}
    (a : Tape 2 h w ps) (p : Points f ps vs) :
    Block 2 h w vs.length ∧ ∃ ids, w = Arena.front ids .nil ∧ PtCells f h vs ids := by
  obtain ⟨ids,k,nd,path,rows⟩ := a.rows
  exact ⟨⟨ids,k,nd,rows.length_eq.trans p.length_eq,path⟩,
    ids,Vertices.front path,pointCells path rows p⟩

theorem Tape.asGuards {f h : Heap} {w : Word} {ps : List Payload} {gs}
    (a : Tape 3 h w ps) (p : Guards f ps gs) :
    Block 3 h w gs.length ∧ ∃ ids, w = Arena.front ids .nil ∧ GuardCells f h gs ids := by
  obtain ⟨ids,k,nd,path,rows⟩ := a.rows
  have head : w = Arena.front ids .nil := by cases ids with | nil => exact path | cons => exact path.1
  exact ⟨⟨ids,k,nd,rows.length_eq.trans p.length_eq,path⟩,ids,head,guardCells path rows p⟩

theorem Split.baseSub {h a f : Heap} (s : Split h a f) : HeapSub f h :=
  fun _ _ lk => s.eq ▸ TieBookWrapper.rightRead s.sep lk

theorem Split.combine {h a g b f : Heap} (s : Split h a g) (t : Split g b f) :
    Split h (a ∪ b) f ∧ a.Disjoint b := by
  have apart := rows_disjoint_union_right.mp (t.eq ▸ s.sep)
  exact ⟨⟨by rw [s.eq,t.eq,Finmap.union_assoc],
    rows_disjoint_union_left.mpr ⟨apart.2,t.sep⟩⟩,apart.1⟩

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
