module

public import DCH.Hull.ChartSlotPeelShelterAlignment
import Mathlib.Tactic

/-! Every visible locator produced by the actual creation call starts without a predecessor link. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation.Unlinked
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

variable {m n k : Memory} {time peak time' peak' dir l r : ℕ}
  {A B : List Cell} {es : List Item}

theorem prepare_blank (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (left : Increasing A) (right : Increasing B)
    (run : prepare.Runs m n time peak) (state : Prepared n dir l r A B es) :
    ∀i∈n.heap.keys,i∉m.heap.keys → i≠l → i≠r → i≠dir →
      FingerTree.Code.read n.heap i 1=some .nil := by
  obtain ⟨dir',l',r',u,first,regs,dd,sl,sr,_,_,_,away,keys,private_,_⟩ :=
    setup_framed m A B lhs rhs a b nd
  obtain ⟨z,es',go,out⟩ := Alignment.build A B u regs sl.cells sr.cells left right nd
  have ar : alignment.Runs u z _ _ := go
  obtain rfl := Reset.unique run (Fragment.join first ar)
  obtain rfl := Word.ptr.inj (state.roots.current.symm.trans out.ready.directory)
  have header (d) := out.effect.read _ _ _ (dd.header d) (.inr (by cases d <;> decide))
  have leftName : l=l' :=
    Word.ptr.inj (Option.some.inj (state.roots.leftHeader.symm.trans (header false)))
  have rightName : r=r' :=
    Word.ptr.inj (Option.some.inj (state.roots.rightHeader.symm.trans (header true)))
  subst l' r'
  intro i hi prev hl hr hd
  apply alignment_blank ar _ hi
  simp [keys,prev,hl,hr,hd]

theorem created_blank {h : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    (ready : Ready h I dir l r A B es)
    (actual : JoinDelete.Physical.MergerOutput.Created h I (locate es) A B) :
    ∀p∈I.visible,FingerTree.Code.read h.heap (locate es p) 1=some .nil := by
  obtain ⟨m,res,lhs,rhs,a,b,executed,handles,rfl⟩ := actual
  have incA : Alignment.Increasing A := ready.order false
  have incB : Alignment.Increasing B := ready.order true
  obtain ⟨dir',lh,rh,n,es',init,prep,_,_,fresh,_⟩ := prepare_framed m A B lhs rhs a b ready.shells incA incB
  have blank := prepare_blank lhs rhs a b ready.shells incA incB init prep
  obtain ⟨r₁,ev,out,root,post,tm,peak⟩ := finish_run n prep I ready.legal ready.left ready.right ready.shells
  have prefix_ := Branch.head finishCode (fun _ => finishStart) init prepare.halt
  obtain ⟨v,done_,report,regs,heap,steps,space⟩ := Branch.continueCall (cb:=createStart) (lb:=createStart) (rb:=createStart)
    (Link.right prepare.length) (fun i => Branch.switch_right _ _ _ i) prefix_ ev
  have same : res=v := Merger.Program.evaluation_unique executed done_
  subst res
  have hreg : v.state.reg 9=.ptr dir' := by rw [regs]; exact root
  intro p hp
  have current : locate es p∈I.visible.map (locate es') := by
    rw [←out,←report,handles]
    exact List.mem_map_of_mem hp
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp current
  rw [←eq]
  have issued := prep.published I ready.legal ready.left ready.right ready.shells
    (⟨v.state.reg,v.state.heap⟩ : Memory) hreg (heap ▸ post)
  have mem : q∈(A++B).map Cell.point := by
    rw [List.map_append,issued.left,issued.right]
    exact List.mem_append.mpr ((Finset.mem_union.mp (upperVertices_subset _ (mem_upperChain.mp hq))).imp List.mem_toFinset.mp List.mem_toFinset.mp)
  obtain ⟨hl,hr,hd⟩ := issued.indexed.privateHeaders _ mem
  obtain ⟨e,he,_,id⟩ := issued.item mem
  have old : locate es' q∉m.heap.keys := fresh _ (List.mem_append_right _ (by
    rw [←id];exact List.mem_map_of_mem he))
  have live : locate es' q∈n.heap.keys := by
    rw [←post.size]
    exact Finmap.mem_of_lookup_eq_some (fetch (post.reported _ hq)).choose_spec.1
  rw [heap]
  exact (post.unchanged _ 1 (by decide) (by decide) (by decide) (.inl (by decide))).trans
    (blank _ live old hl hr hd)

end DCH.Merger.Physical.SharedHandle.Creation.Unlinked
