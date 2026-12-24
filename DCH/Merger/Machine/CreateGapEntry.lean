module

public import DCH.Merger.Machine.ReplaceResidentCreate
public import DCH.Merger.Machine.BridgeGapOrientation

/-! Open the original public output packet and recover the directory
and both source headers from its first visible public handle. The guard
also covers both the wholly empty case and one empty source. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode Capture
open scoped Classical

def testSources : Code := .branch (.equal 20 5) (assign (.clear 18)) (.branch (.equal 21 5) (assign (.clear 18)) (assign (.copy 36 18)))
def fromPacket : Code := .seq (load 2 0 36) <| .seq (load 36 8 9) <| .seq (load 9 3 16) <| .seq (load 9 4 17) <|
  .seq (load 16 1 20) <| .seq (load 17 1 21) testSources
def enter : Code := .seq (assign (.clear 5)) <| .seq (set 19 0) (.branch (.equal 2 5) (assign (.clear 18)) fromPacket)

theorem from_packet (s : Mem) (nil_ : s.reg 5=.nil) {n p dir l r : ℕ} {A B : List Cell}
    (ptr : s.reg 2=.ptr n) (first : read s.heap n 0=some (.ptr p)) (parent : read s.heap p 8=some (.ptr dir))
    (left : read s.heap dir 3=some (.ptr l)) (right : read s.heap dir 4=some (.ptr r))
    (lhs : read s.heap l 1=some (head A)) (rhs : read s.heap r 1=some (head B)) :
    ∃t,fromPacket.exec s=some t ∧ t.heap=s.heap ∧ t.reg 2=s.reg 2 ∧ t.reg 5=.nil ∧ t.reg 19=s.reg 19 ∧
      t.reg 36=.ptr p ∧ t.reg 16=.ptr l ∧ t.reg 17=.ptr r ∧ t.reg 18=(if A=[] ∨ B=[] then .nil else .ptr p) := by
  let a := s.put 36 (.ptr p)
  let b := a.put 9 (.ptr dir)
  let c := b.put 16 (.ptr l)
  let d := c.put 17 (.ptr r)
  let e := d.put 20 (head A)
  let f := e.put 21 (head B)
  let t := f.put 18 (if A=[] ∨ B=[] then .nil else .ptr p)
  have a_ : (load 2 0 36 : Code).exec s=some a := read_exec ptr first
  have b_ : (load 36 8 9 : Code).exec a=some b := read_exec (s:=a) rfl parent
  have c_ : (load 9 3 16 : Code).exec b=some c := read_exec (s:=b) rfl left
  have d_ : (load 9 4 17 : Code).exec c=some d := read_exec (s:=c) rfl right
  have e_ : (load 16 1 20 : Code).exec d=some e := read_exec (s:=d) rfl lhs
  have f_ : (load 17 1 21 : Code).exec e=some f := read_exec (s:=e) rfl rhs
  have test_ : testSources.exec f=some t := by
    cases A <;> cases B <;> simp [testSources,Script.exec,Comparison.target,nil_,f,e,d,c,b,a,t,Store.put,Function.update,head,assign,Atom.exec,Assignment.eval]
  exact ⟨t,by simp only [fromPacket,Script.exec,a_,b_,c_,d_,e_,f_,test_,Option.bind_some],rfl,rfl,nil_,rfl,rfl,rfl,rfl,by simp [t,Store.put]⟩

theorem enter_run (s : Mem) {h I A B loc room ids} (packet : ResidentPacket s h I A B loc room ids)
    {dir l r es} {regs : Fin 10→Word} (ready : Ready ⟨regs,h⟩ I dir l r A B es) (agree : ∀q∈(A++B).map Cell.point,locate es q=loc q) :
    ∃u,enter.exec s=some u ∧ u.heap=s.heap ∧ u.reg 2=s.reg 2 ∧ u.reg 5=.nil ∧ u.reg 19=.scalar 0 ∧
      (u.reg 18=.nil ↔ A=[] ∨ B=[]) ∧
      (A≠[] → B≠[] → u.reg 36=nextAt (I.visible.map loc) .nil ∧ u.reg 16=.ptr l ∧ u.reg 17=.ptr r) := by
  let v := (s.put 5 .nil).put 19 (.scalar 0)
  have warm {u : Mem} : (.branch (.equal 2 5) (assign (.clear 18)) fromPacket : Code).exec v=some u → enter.exec s=some u := by
    intro yes;exact yes
  have lift {i f w} (rd : read h i f=some w) : read v.heap i f=some w := allocated_read packet.allocated rd
  have hn (xs : List Cell) : nextAt (xs.map Cell.addr) .nil=head xs := by cases xs <;> rfl
  cases cut : I.visible with
  | nil =>
    have empty : A=[] ∨ B=[] := by
      by_contra! both
      let c := A.head both.1
      have pt : c.point∈I.points := Finset.mem_union_left _ (List.mem_toFinset.mpr (ready.left ▸ List.mem_map_of_mem (List.head_mem both.1)))
      obtain ⟨⟨a,ha,_⟩,_⟩ := vertex_span_of_inputs pt pt
      have mem : a∈I.visible := mem_upperChain.mpr ha
      simp [cut] at mem
    have nodes := packet.packet;rw [cut,List.map_nil] at nodes
    have ptr : s.reg 2=.nil := by generalize hp : s.reg 2=w at nodes ⊢;cases nodes;rfl
    let t := v.put 18 .nil
    refine ⟨t,warm (by simp [Script.exec,Comparison.target,show v.reg 2=.nil from ptr,show v.reg 5=.nil from rfl,t,assign,Atom.exec,Assignment.eval]),rfl,rfl,rfl,rfl,
      ⟨fun _ => empty,fun _ => rfl⟩,fun na nb => (empty.elim na nb).elim⟩
  | cons q qs =>
    have nodes := packet.packet;rw [cut,List.map_cons] at nodes
    obtain ⟨n,ptr,read_⟩ : ∃n,s.reg 2=.ptr n ∧ read s.heap n 0=some (.ptr (loc q)) := by
      generalize ep : s.reg 2=w at nodes ⊢
      cases nodes with
      | @cons i _ row tail _ lookup base _ =>
        have lk : s.heap.lookup i=some (show Fin 9→Word from row) := lookup
        exact ⟨i,rfl,by change (s.heap.lookup i).map (fun a => a 0)=_;rw [lk];exact congrArg some base⟩
    have seen : q∈I.visible := cut ▸ List.mem_cons_self
    have m : q∈(A++B).map Cell.point := by simpa [Inputs.points,←ready.left,←ready.right] using upperVertices_subset _ (mem_upperChain.mp seen)
    have orig := (ready.indexed.refs q m).2.2.1
    obtain ⟨u,act,heap,port,nil_,zero,head_,left,right,flag⟩ := from_packet v rfl ptr read_ (lift ((agree q m) ▸ orig))
      (lift (ready.directory.header false)) (lift (ready.directory.header true)) (lift (hn A ▸ ready.roots.leftSource.forward.1))
      (lift (hn B ▸ ready.roots.rightSource.forward.1))
    refine ⟨u,warm (by simp [Script.exec,Comparison.target,show v.reg 2=.ptr n from ptr,show v.reg 5=.nil from rfl,act]),heap,port,nil_,zero,?_,?_⟩
    · rw [flag];by_cases any : A=[] ∨ B=[] <;> simp [any]
    · intro _ _;exact ⟨by simpa [cut,nextAt] using head_,left,right⟩

end DCH.Merger.Physical.PaperReplace.GapCreate
