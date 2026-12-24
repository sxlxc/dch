module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Tape

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row)
open SymbolicCreate MergerBands

abbrev Points (f : Heap) (ps : List Payload) (vs : List PerturbCmp.TaggedPoint) :=
  List.Forall₂ (fun p v => ∃ i, p = point (.ptr i) ∧ TaggedPointRow f i v) ps vs

def Guards (f : Heap) (ps : List Payload) (gs : List SymCutGuard) :=
  List.Forall₂ (fun p g => ∃ i l r, p = ![.ptr i,.ptr l,.ptr r] ∧
    SymShortcutRow f i g.cut ∧ SymXRow f l g.lo ∧ SymXRow f r g.hi) ps gs

theorem pointCells {f h : Heap} {w : Word} {ids : List ℕ} {ps : List Payload} {vs}
    (path : Spine 2 h w ids)
    (rows : List.Forall₂ (fun a p => ∃ r : Row, h.lookup a = some r ∧
      ∀ i : Fin 3, (i.castLE (by decide) : Fin 10) ≠ 2 → r (i.castLE (by decide)) = p i) ids ps)
    (points : Points f ps vs) : PtCells f h vs ids := by
  induction rows generalizing vs w with
  | nil => cases points; trivial
  | @cons a p ids ps fields _ ih =>
    cases points with
    | cons pt tail =>
      obtain ⟨i,rfl,point_⟩ := pt
      obtain ⟨_,r,lk,links⟩ := path
      obtain ⟨v,rd,words⟩ := fields
      obtain rfl := Option.some.inj (rd.symm.trans lk)
      exact ⟨⟨_,i,lk,words 0 (by decide),words 1 (by decide),Vertices.front links,point_⟩,
        ih links tail⟩

theorem guardCells {f h : Heap} {w : Word} {ids : List ℕ} {ps : List Payload} {gs}
    (path : Spine 3 h w ids)
    (rows : List.Forall₂ (fun a p => ∃ r : Row, h.lookup a = some r ∧
      ∀ i : Fin 3, (i.castLE (by decide) : Fin 10) ≠ 3 → r (i.castLE (by decide)) = p i) ids ps)
    (guards : Guards f ps gs) : GuardCells f h gs ids := by
  induction rows generalizing gs w with
  | nil => cases guards; trivial
  | @cons a p ids ps fields _ ih =>
    cases guards with
    | cons guard tail =>
      obtain ⟨i,l,r,rfl,cut,lo,hi⟩ := guard
      obtain ⟨_,row,lk,links⟩ := path
      obtain ⟨v,rd,words⟩ := fields
      obtain rfl := Option.some.inj (rd.symm.trans lk)
      exact ⟨⟨_,i,l,r,lk,words 0 (by decide),words 1 (by decide),words 2 (by decide),
        (by cases ids with | nil => exact links | cons => exact links.1),cut,lo,hi⟩,ih links tail⟩

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
