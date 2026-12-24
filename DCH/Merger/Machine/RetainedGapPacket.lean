module

public import DCH.Merger.Machine.RetainedGapCall
public import DCH.Merger.Machine.CreateGapPublic

/-! Decode an actual retained singleton argument. With separate source
domains its only admissible reused base is the old base of the pivot.
The fresh-base and reused-base paths both reclaim exactly what the
marshaller allocated. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode
open scoped Classical

theorem alloc_size (P : Program) (s : P.machine.State) (a b : Word) :
    (P.allocPair s a b).1.heap.keys.card=s.heap.keys.card+1 := by
  have keys : (P.allocPair s a b).1.heap.keys=insert s.fresh s.heap.keys := by ext i;simp [Program.allocPair,Finmap.mem_keys]
  rw [keys,Finset.card_insert_of_notMem (fresh_not_mem s)]

theorem retained_packet (P : Routine R F) (s : (interface P).machine.State) {I A B loc room} (img : Image s.heap I A B loc room)
    {d p} (member : p∈I.side d) (ex : exclusive I) (reuse : Point→Option ℕ)
    (policy : ∀i,reuse p=some i → (basesOf A B).owns I p i) :
    let pack := (interface P).marshalUsing s reuse [p]
    ∃old∈cells d A B,∃x : Cell,old.point=p ∧ x.point=p ∧ pack.bases=[(x.point,x.base)] ∧ pack.head=.ptr x.addr ∧
      Extends s.heap pack.state.heap ∧ HasPayload pack.state.heap x ∧ x.addr∉s.heap.keys ∧
      (x.base∉s.heap.keys ∨ x.base∈(A++B).map Cell.base) ∧ pack.state.heap.keys.card=s.heap.keys.card+(if old.base=x.base then 1 else 2) := by
  obtain ⟨dir,l,r,es,regs,ready,_⟩ := img.public_.table
  obtain ⟨old,hm,rfl⟩ := ready.find member
  have oldData := Retained.payload_old ready (Retained.side_in (d:=d) hm)
  obtain ⟨row,lookup,vx,vy⟩ := oldData.2
  have oldLive : old.base∈s.heap.keys := Finmap.mem_of_lookup_eq_some lookup
  have allowed (i) (r : reuse old.point=some i) : old.base=i := by
    obtain ⟨t,own,eq⟩ := policy i r
    have fixed : t=d := by
      cases t <;> cases d <;> first | rfl | exact (Finset.disjoint_left.mp ex (List.mem_toFinset.mpr own) (List.mem_toFinset.mpr member)).elim |
        exact (Finset.disjoint_left.mp ex (List.mem_toFinset.mpr member) (List.mem_toFinset.mpr own)).elim
    subst t;exact (ready.base_id hm).symm.trans eq
  let small : Creation.program.machine.State := ⟨createStart,fun _=>.nil,s.heap⟩
  let a := Creation.program.marshalUsing small reuse [old.point]
  let pack := (interface P).marshalUsing s reuse [old.point]
  obtain ⟨xs,decoded⟩ := decode_packet (code:=createCode) (entry:=createStart) small reuse [old.point] (by
    intro q mq i eq
    obtain rfl : q=old.point := List.mem_singleton.mp mq
    exact ⟨row,allowed i eq ▸ lookup,vx,vy⟩)
  obtain ⟨x,rfl⟩ : ∃x,xs=[x] := by
    cases xs with
    | nil => cases decoded.values
    | cons x xs =>
      obtain ⟨_,tail⟩ := List.cons.inj decoded.values
      exact ⟨x,by rw [List.map_eq_nil_iff.mp tail]⟩
  have wide := marshal_wide P small s rfl reuse [old.point]
  have xp : x.point=old.point := (List.cons.inj decoded.values).1
  have bs : pack.bases=[(x.point,x.base)] := wide.2.2.symm.trans decoded.bases.symm
  have fresh_ := decoded.fresh x.addr (by simp)
  refine ⟨old,hm,x,rfl,xp,bs,wide.2.1.symm.trans decoded.head_eq.symm,wide.1 ▸ decoded.old,
    wide.1 ▸ Chain.hasPayload decoded.chain List.mem_cons_self,fresh_,?_⟩
  cases eq : reuse old.point with
  | some i =>
    have val : x.base=i := by simpa [pack,Program.marshalUsing,eq,xp] using bs.symm
    have same := (allowed i eq).trans val.symm
    refine ⟨.inr (same ▸ List.mem_map_of_mem (f:=Cell.base) (Retained.side_in (d:=d) hm)),?_⟩
    simp only [Program.marshalUsing,eq,same,ite_true];exact alloc_size ..
  | none =>
    have val : x.base=s.fresh := by simpa [pack,Program.marshalUsing,eq,xp] using bs.symm
    have ne : old.base≠x.base := fun same => fresh_not_mem s ((same.trans val) ▸ oldLive)
    let mid := ((interface P).allocPair s (.scalar old.point.1) (.scalar old.point.2)).1
    have size : mid.heap.keys.card=s.heap.keys.card+1 := by
      exact alloc_size ..
    have final_ : pack.state.heap.keys.card=mid.heap.keys.card+1 := by
      simp only [pack,Program.marshalUsing,eq];exact alloc_size ..
    exact ⟨.inl (val ▸ fresh_not_mem s),by rw [final_,size];simp [ne,Nat.add_assoc]⟩

end DCH.Merger.Physical.PaperReplace.GapCreate
