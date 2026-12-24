module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Scratch

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Mem Split)
open SymbolicCreate MergerBands
open scoped Classical

theorem renewRegs_guards (v m g b) : renewRegs v m g b cInGuards = g := by simp [renewRegs]
theorem renewRegs_markers (v m g b) : renewRegs v m g b cInMarkers = m := by simp +decide [renewRegs]
theorem renewRegs_vertices (v m g b) : renewRegs v m g b cInVertices = v := by simp +decide [renewRegs]
theorem renewRegs_gaps (v m g b) : renewRegs v m g b cInGaps = b := by simp +decide [renewRegs]

theorem pointCells_move {base a b : Heap} {ps ids} (inc : HeapSub a b)
    (cells : PtCells base a ps ids) : PtCells base b ps ids := by
  induction ps generalizing ids with
  | nil => cases ids <;> exact cells
  | cons p ps ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨r,j,lk,rest⟩,tail⟩ := cells
      exact ⟨⟨r,j,inc _ _ lk,rest⟩,ih tail⟩

theorem guardCells_move {base a b : Heap} {gs ids} (inc : HeapSub a b)
    (cells : GuardCells base a gs ids) : GuardCells base b gs ids := by
  induction gs generalizing ids with
  | nil => cases ids <;> exact cells
  | cons g gs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨r,c,l,k,lk,rest⟩,tail⟩ := cells
      exact ⟨⟨r,c,l,k,inc _ _ lk,rest⟩,ih tail⟩

theorem heapLeft (a b : Heap) : HeapSub a (a ∪ b) := fun _ _ => TieBookWrapper.leftRead
theorem heapRight {a b : Heap} (sep : a.Disjoint b) : HeapSub b (a ∪ b) :=
  fun _ _ => TieBookWrapper.rightRead sep

theorem subTrans {a b c : Heap} (ab : HeapSub a b) (bc : HeapSub b c) : HeapSub a c :=
  fun i r lk => bc i r (ab i r lk)

theorem assemble {w : Renew.Window} {base h h₁ h₂ h₃ h₄ av am ag ab : Heap}
    {v m g b : Word} {vp mp gp : List Payload} {ids : List ℕ}
    (baseSub : HeapSub base h) (one : Split h₁ av h) (two : Split h₂ am h₁)
    (three : Split h₃ ag h₂) (four : Split h₄ ab h₃)
    (vrows : Tape 2 av v vp) (mrows : Tape 2 am m mp) (grows : Tape 3 ag g gp)
    (vertices : Points base vp w.vertices) (markers : Points base mp w.markers)
    (guards : Guards base gp w.guards) (gaps : GapCells base ab w.gaps ids)
    (bb : Block 2 ab b w.gaps.length) (path : Spine 2 ab b ids) :
    Scratch w base h h₄ v m g b := by
  obtain ⟨vb,vi,vf,vc⟩ := vrows.asPoints vertices
  obtain ⟨mb,mi,mf,mc⟩ := mrows.asPoints markers
  obtain ⟨gb,gi,gf,gc⟩ := grows.asGuards guards
  obtain ⟨vm,dm⟩ := Split.combine two one
  obtain ⟨vmg,dg⟩ := Split.combine three vm
  obtain ⟨all_,db⟩ := Split.combine four vmg
  let d := renewRegs v m g b
  let a := ab ∪ (ag ∪ (am ∪ av))
  have block : Blocks (fun i => d (cReg i)) Renew.inputs a := by
    have vb' : Block 2 av (d cInVertices) w.vertices.length := by
      dsimp only [d]; rwa [renewRegs_vertices]
    have mb' : Block 2 am (d cInMarkers) w.markers.length := by
      dsimp only [d]; rwa [renewRegs_markers]
    have gb' : Block 3 ag (d cInGuards) w.guards.length := by
      dsimp only [d]; rwa [renewRegs_guards]
    have bb' : Block 2 ab (d cInGaps) w.gaps.length := by
      dsimp only [d]; rwa [renewRegs_gaps]
    have last := vb'.cons (heads:=fun i => d (cReg i)) (i:=2) (b:=∅) (rows_disjoint_comm (TieBookWrapper.emptySep _)) .nil
    rw [Finmap.union_empty] at last
    exact bb'.cons (i:=3) db (gb'.cons (i:=0) dg (mb'.cons (i:=1) dm last))
  have size : a.keys.card = w.size := by
    rw [show a = _ from rfl,rows_union_card db,rows_union_card dg,rows_union_card dm,
      vb.count,mb.count,gb.count,bb.count,Renew.Window.size]; omega
  have subA : HeapSub a (a ∪ base) := heapLeft _ _
  have subG : HeapSub ag a := subTrans (heapLeft _ _) (heapRight db)
  have subM : HeapSub am a := subTrans (heapLeft _ _) (subTrans (heapRight dg) (heapRight db))
  have subV : HeapSub av a := subTrans (heapRight dm) (subTrans (heapRight dg) (heapRight db))
  have sep : base.keys ⊆ h.keys → a.Disjoint base := fun inc =>
    rows_disjoint_iff_keys.mpr ((rows_disjoint_iff_keys.mp all_.sep).mono_right inc)
  refine ⟨a,all_,?_⟩
  exact ⟨⟨a,rfl,sep (fun i mem => by
      obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
      exact Finmap.mem_of_lookup_eq_some (baseSub _ _ lk)),size,block⟩,
    ⟨gi,(renewRegs_guards ..).trans gf,guardCells_move (subTrans subG subA) gc⟩,
    ⟨mi,(renewRegs_markers ..).trans mf,pointCells_move (subTrans subM subA) mc⟩,
    ⟨vi,(renewRegs_vertices ..).trans vf,pointCells_move (subTrans subV subA) vc⟩,
    ⟨ids,(renewRegs_gaps ..).trans (Vertices.front path),
      Gaps.liftCells gaps (fun _ _ => id) (subTrans (heapLeft _ _) subA)⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
