module

public import DCH.Merger.Machine.LostEqualityCrossBatch

/-! Track exactly which callback allocated a given row. Fresh
public records, private cells and face snapshots are pairwise disjoint
and cannot collide with any retained input record. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture
open CertificateDifference (Column Proposal)
open scoped Classical

variable {side : Bool} {cur stop : Word} {s t : Mem} {qs : List Point}
  {old : Point→Option OwnerPair} {edges : Point→Proposal} {items : Point→Binding} {work : ℕ}

variable {q r : Point} {i : ℕ}

theorem BatchResult.member (_pass : BatchResult side cur stop s qs edges old t items work) (m : q∈qs)
    (inRow : i∈(items q).ids (old q)) : i∈batchIds old items qs := by
  rw [batchIds_flat]
  exact List.mem_flatMap.mpr ⟨q,List.mem_reverse.mpr m,inRow⟩

theorem BatchResult.fresh (pass : BatchResult side cur stop s qs edges old t items work) (m : q∈qs)
    (inRow : i∈(items q).ids (old q)) : i∉s.heap.keys :=
  separate_nodes pass.alloc i (pass.member m inRow)

theorem BatchResult.face_new (pass : BatchResult side cur stop s qs edges old t items work) (m : q∈qs) :
    (items q).face.addr∉s.heap.keys := pass.fresh m List.mem_cons_self

theorem BatchResult.issued (pass : BatchResult side cur stop s qs edges old t items work) (m : q∈qs)
    (new : old q=none) (id : i∈(items q).owners.ids) : i∉s.heap.keys :=
  pass.fresh m (by simp [Binding.ids,new,id])

theorem BatchResult.separate (pass : BatchResult side cur stop s qs edges old t items work)
    (mq : q∈qs) (mr : r∈qs) (inQ : i∈(items q).ids (old q)) (inR : i∈(items r).ids (old r)) :
    q=r := by
  have dup := pass.alloc.nodup
  rw [batchIds_flat,List.nodup_flatMap] at dup
  have sep := dup.2
  have uniq : ∀x∈qs.reverse,∀y∈qs.reverse,x≠y → List.Disjoint ((items x).ids (old x)) ((items y).ids (old y)) := by
    intro x hx y hy diff
    let _ : Std.Symm (fun x y => List.Disjoint ((items x).ids (old x)) ((items y).ids (old y))) :=
      ⟨fun _ _ h => h.symm⟩
    exact sep.forall hx hy diff
  by_contra ne
  exact uniq q (List.mem_reverse.mpr mq) r (List.mem_reverse.mpr mr) ne inQ inR

theorem BatchResult.row_distinct (pass : BatchResult side cur stop s qs edges old t items work)
    (m : q∈qs) : ((items q).ids (old q)).Nodup := by
  have nd := pass.alloc.nodup
  rw [batchIds_flat,List.nodup_flatMap] at nd
  exact nd.1 q (List.mem_reverse.mpr m)

theorem Binding.cell_member (item : Binding) (side : Bool) : item.owners.cell side∈item.owners.ids := by
  cases side <;> simp [OwnerPair.cell,OwnerPair.ids]

theorem BatchResult.cell_member (_pass : BatchResult side cur stop s qs edges old t items work)
    (new : old q=none) : (items q).owners.cell side∈(items q).ids (old q) := by
  simp [Binding.ids,new,(items q).cell_member side]

theorem BatchResult.off_public (pass : BatchResult side cur stop s qs edges old t items work)
    (mq : q∈qs) (mr : r∈qs) (new : old r=none)
    (mem : i=(items q).face.addr ∨ old q=none ∧ i=(items q).owners.cell side) :
    i≠(items r).owners.publicId := by
  have lhs : i∈(items q).ids (old q) := by
    rcases mem with rfl|⟨absent,rfl⟩
    · exact List.mem_cons_self
    · exact pass.cell_member absent
  intro eq
  have rhs : i∈(items r).ids (old r) := by simp [Binding.ids,OwnerPair.ids,new,eq]
  obtain rfl := pass.separate mq mr lhs rhs
  have unique := pass.row_distinct mq
  simp only [Binding.ids,new,Option.isSome_none,Bool.false_eq_true,↓reduceIte,OwnerPair.ids,List.nodup_cons,
    List.mem_cons,List.not_mem_nil,or_false,not_or] at unique
  rcases mem with rfl|⟨_,rfl⟩
  · exact unique.1.1 eq
  · cases side
    · exact unique.2.1.1 eq.symm
    · exact unique.2.1.2 eq.symm

end DCH.Merger.Physical.PaperReplace.EqualityIndex
