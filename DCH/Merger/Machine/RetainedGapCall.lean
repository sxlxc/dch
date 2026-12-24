module

public import DCH.Merger.Machine.RetainedGapImage

/-! The 192-register retained Replace branch runs from the public handle
and singleton packet. It recovers the source directory from the handle
and returns no output nodes. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode Capture
open scoped Classical

def retainCore (d : Bool) : Routine 10 9 := ⟨_,(Retained.program d).first,(Retained.program d).code⟩
def retain (d : Bool) : Routine R F := .seq 5 ((load 0 8 9 : Code).code 5) ((retainCore d).bank 182)

theorem no_opposite {s : Memory} {I dir l r A B es g old} (ready : Ready s I dir l r A B es) (ex : exclusive I)
    (m : old∈cells g A B) : Retained.opposite g A B old=none := by
  cases eq : Retained.opposite g A B old with
  | none => rfl
  | some z =>
    have y : z∈cells (!g) A B := List.mem_of_find?_eq_some eq
    have same : z.point=old.point := of_decide_eq_true (List.find?_some (p:=fun v : Cell => decide (v.point=old.point)) eq)
    have l : old.point∈(I.side g).toFinset := List.mem_toFinset.mpr (ready.side_points g ▸ List.mem_map_of_mem (f:=Cell.point) m)
    have r : old.point∈(I.side (!g)).toFinset := List.mem_toFinset.mpr (same ▸ ready.side_points (!g) ▸ List.mem_map_of_mem (f:=Cell.point) y)
    cases g
    · exact (Finset.disjoint_left.mp ex l r).elim
    · exact (Finset.disjoint_left.mp ex r l).elim

theorem retain_run (s : Mem) {h I A B loc room} (img : Image h I A B loc room) {d old x} (member : old∈cells d A B)
    (ex : exclusive I) (ext : Extends h s.heap) (fresh : x.addr∉h.keys) (packet : HasPayload s.heap x)
    (same : x.point=old.point) (base : x.base∉h.keys ∨ x.base∈(A++B).map Cell.base)
    (port : s.reg 0=.ptr (loc old.point)) (arg : s.reg 1=.ptr x.addr) :
    let tr := Retained.change old x
    ∃t : Mem,(retain d).Runs s t 39 s.size ∧ t.reg 2=.nil ∧
      Image t.heap I (A.map tr) (B.map tr) loc room ∧
      (basesOf A B).update (basesOf (A.map tr) (B.map tr)) I d old.point [(x.point,x.base)] ∧
      (∀q∈I.visible,∀i,read h (loc q) 0=some (.ptr i) → (basesOf (A.map tr) (B.map tr)).owns I q i → read t.heap (loc q) 0=some (.ptr i)) ∧
      t.size+(if old.base=x.base then 1 else 2)=s.size := by
  obtain ⟨dir,l,r,es,regs,ready,agree,priv⟩ := img.private_
  have at_ := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in member)
  let u := s.put 9 (.ptr dir)
  have en : (load 0 8 9 : Code).exec s=some u := read_exec port (Extends.read ext (agree _ at_ ▸ (ready.indexed.refs _ at_).2.2.1))
  let m : Memory := ⟨(u.base (R:=10) (K:=182)).reg,s.heap⟩
  let ctx : Retained.Context ⟨regs,h⟩ m I dir l r A B es d old x :=
    ⟨ready,member,ext,fresh,packet,same,by change u.reg 0=_;rw [agree _ at_];exact port,arg⟩
  obtain ⟨b,n,c,prior,walk,chosen,heap,current,_,nil_,root⟩ := ctx.execute
  let done_ : Retained.Done ⟨regs,h⟩ m n I dir l r A B es d old x b c := ⟨ctx,prior,chosen,heap,current⟩
  have short : (retainCore d).Runs (u.base (R:=10) (K:=182)) ⟨n.regs,n.heap⟩ 37 u.size :=
    ⟨(Retained.program d).last,(Retained.program d).halt,walk⟩
  let t := (⟨n.regs,n.heap⟩ : Store 10 9).extend (u.extra (R:=10) (K:=182))
  have branch : ((retainCore d).bank 182).Runs u t 37 u.size := by simpa only [Store.extend_base] using (retainCore d).bank_runs (u.extra (R:=10) (K:=182)) short
  have result := retained_image img done_ agree priv base (root.trans rfl)
  have size := Retained.final_size (a:=locate es old.point) chosen (prior.rows d old (by cases d <;> rfl)).2 packet
  rw [←heap,no_opposite ready ex member] at size
  exact ⟨t,(Routine.seq_runs 5 ((load 0 8 9 : Code).sound 5 en).1 branch).mono (by decide) (le_of_eq (max_self _)),nil_,
    result.1,result.2.1,result.2.2,by change n.heap.keys.card+(if old.base=x.base then 1 else 2)=m.heap.keys.card;simpa [Retained.guard,Rebase.keepBase] using size⟩

end DCH.Merger.Physical.PaperReplace.GapCreate
