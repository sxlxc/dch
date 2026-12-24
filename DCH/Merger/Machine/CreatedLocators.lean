module

public import DCH.Merger.Machine.CreatePublic
import Mathlib.Tactic

/-! The initialized public table satisfies the same coordinate, base
identity and dereference requirements used by later replacements. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code SourceSplice Alignment
open scoped Classical

theorem Ready.members {m I dir l r A B es} (ready : Ready m I dir l r A B es) {d : Bool} {v : Cell} (mem : v∈if d then B else A) :
    ∃ e∈es, e.group.owners.atSide d=some v ∧ v.point=e.group.primary.point ∧ locate es v.point=e.addr := by
  rw [←ready.side] at mem
  obtain ⟨e,he,oc⟩ := List.mem_filterMap.mp mem
  obtain ⟨base,owns⟩ := (ready.refs e he).1
  have eq := (owns.rows d v oc).1
  exact ⟨e,he,oc,eq,eq ▸ locate_mem ready.points he⟩

theorem Ready.base_id {m I dir l r A B es} (ready : Ready m I dir l r A B es) {d : Bool} {v : Cell} (mem : v∈if d then B else A) :
    basesOf A B d v.point=v.base := by
  have eq : (if d then B else A).map Cell.point=I.side d := by cases d <;> first | exact ready.left | exact ready.right
  have order := BaseChain.of_canonical (ready.legal.side_canonical d)
  exact SoloMachine.searchBase_mem (eq ▸ order.increasing.imp (fun lt e => lt.ne (congrArg Prod.fst e))) mem

theorem Ready.find {m I dir l r A B es} (ready : Ready m I dir l r A B es) {d : Bool} {p : Point} (mem : p∈I.side d) :
    ∃ v ∈ (if d then B else A), v.point=p := by
  have eq : (if d then B else A).map Cell.point=I.side d := by cases d <;> first | exact ready.left | exact ready.right
  exact List.mem_map.mp (eq ▸ mem)

private theorem pointAt {s : program.machine.State} {v : Cell} (data : Base s.heap v) : program.pointAt s v.base=some v.point := by
  obtain ⟨rec_,lk,x,y⟩ := data
  simp [Program.pointAt,show program.field 0=(0 : Fin 9) from rfl,show program.field 1=(1 : Fin 9) from rfl,lk,x,y]

theorem Rep.stored {s I loc bases} (state : Rep s I loc bases) {d p} (mem : p∈I.side d) :
    program.pointAt s (bases d p)=some p := by
  obtain ⟨dir,l,r,A,B,es,ready,_,_,rfl⟩ := state
  obtain ⟨v,hv,rfl⟩ := ready.find mem
  obtain ⟨e,he,oc,_,_⟩ := ready.members hv
  obtain ⟨_,handle⟩ := (ready.refs e he).1
  rw [ready.base_id hv]; exact pointAt (handle.rows d v oc).2.2

theorem Rep.deref {s I loc bases} (state : Rep s I loc bases) {p : Point} (visible : p∈I.visible) :
    ∃ addr, bases.owns I p addr ∧ program.baseOf s (loc.locate p)=some addr := by
  obtain ⟨dir,l,r,A,B,es,ready,_,rfl,rfl⟩ := state
  have src := upperVertices_subset _ (mem_upperChain.mp visible)
  have side_ : ∃ d, p∈I.side d := by
    change p∈I.left.toFinset∪I.right.toFinset at src
    exact (Finset.mem_union.mp src).elim (fun h => ⟨false,List.mem_toFinset.mp h⟩) (fun h => ⟨true,List.mem_toFinset.mp h⟩)
  obtain ⟨d,hp⟩ := side_
  obtain ⟨v,hv,rfl⟩ := ready.find hp
  obtain ⟨e,he,_,pt,where_⟩ := ready.members hv
  obtain ⟨base,hand⟩ := (ready.refs e he).1
  obtain ⟨owner_,q,oc,stored⟩ := hand.owned
  have member : q∈if owner_ then B else A := by rw [←ready.side]; exact List.mem_filterMap.mpr ⟨e,he,oc⟩
  have eq : q.point=v.point := (hand.rows owner_ q oc).1.trans pt.symm
  have inSide : q.point∈I.side owner_ := by
    have sideEq : (if owner_ then B else A).map Cell.point=I.side owner_ := by cases owner_ <;> first | exact ready.left | exact ready.right
    rw [←sideEq]; exact List.mem_map_of_mem member
  obtain ⟨rec_,lk,primary⟩ := fetch hand.primary
  change s.heap.lookup e.addr=some rec_ at lk
  exact ⟨base,⟨owner_,eq ▸ inSide,eq ▸ (ready.base_id member).trans stored⟩,
    by change program.baseOf s (locate es v.point)=some base
       rw [where_]; simp [Program.baseOf,show program.field 0=(0 : Fin 9) from rfl,lk,primary]⟩

theorem Rep.valid {s I loc bases} (rep : Rep s I loc bases) : loc.Valid I := by
  intro p hp
  obtain ⟨addr,⟨d,hd,db⟩,base⟩ := rep.deref hp
  have stored := rep.stored hd
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := rep
  change (program.baseOf s _).bind (program.pointAt s)=some p
  simp [base,←db,stored]

end DCH.Merger.Physical.SharedHandle.Creation
