module

public import DCH.Merger.Machine.IndexedState
import Mathlib.Tactic

/-! Recover the ordered table used in the public merger specification
from the records of an indexed heap. The table is ghost data: the
recovery does not execute or charge a second creation in that heap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code SourceSplice Alignment
open scoped Classical

theorem Indexed.table {m I dir l r A B loc} (s : Indexed m I dir l r A B loc) :
    ∃ es, Ready m I dir l r A B es ∧ ∀ p∈(A++B).map Cell.point, locate es p=loc p := by
  let u := (((m.set 0 (head A)).set 1 (head B)).set 2 .nil).set 9 (.ptr dir)
  have inp : Input u A B dir := by constructor <;> simp [u,Memory.set,Function.update]
  have ord (d : Bool) : Increasing (cells d A B) := by
    have chain := (BaseChain.of_canonical (s.legal.side_canonical d)).increasing
    have pts : (cells d A B).map Cell.point=I.side d := by cases d <;> first | exact s.left | exact s.right
    rw [←pts] at chain
    exact (List.pairwise_map (f:=Cell.point) (R:=fun p q : Point => p.1<q.1)).mp chain
  obtain ⟨_,raw,_,o⟩ := Alignment.build A B u inp s.roots.leftSource.cells s.roots.rightSource.cells (ord false) (ord true) s.unique
  let move (e : Item) : Item := ⟨e.group,loc e.group.primary.point⟩
  let es := raw.map move
  have mapped : es.map (fun e => e.group.primary.point)=raw.map (fun e => e.group.primary.point) := by simp [es,move]
  have pu : (es.map (fun e => e.group.primary.point)).Nodup := mapped ▸ o.points
  have inSource {e : Item} (he : e∈raw) : e.group.primary.point∈(A++B).map Cell.point := List.mem_map_of_mem (o.primary_mem he)
  have seen {e : Item} (he : e∈raw) : locate es e.group.primary.point=loc e.group.primary.point :=
    locate_mem pu (List.mem_map_of_mem (f:=move) he)
  have sides (d : Bool) : raw.filterMap (fun e => e.group.owners.atSide d)=cells d A B := by cases d <;> first | exact o.left | exact o.right
  have ownerEq {e : Item} (he : e∈raw) : e.group.owners=occurrences A B e.group.primary.point := by
    have component (d : Bool) := owned_group d he (fun f hf b v hv => ((o.ok f hf).1.rows b v hv).1) sides o.points ord
    exact congrArg₂ Owners.mk (component false) (component true)
  have assignment {p : Point} (hp : p∈(A++B).map Cell.point) : locate es p=loc p := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨e,he,_,_,eq,_⟩ := o.member hv
    exact eq ▸ seen he
  refine ⟨es,⟨s.legal,s.roots,s.directory,s.left,s.right,s.unique,?_,pu,?_,?_,s.reserved,?_,?_⟩,fun _ hp => assignment hp⟩
  · have nodup := o.points.map_on (f:=loc) (by
      intro x hx y hy same
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
      exact s.uniqueHandle _ (inSource he) _ (inSource hf) same)
    simpa [es,move,Function.comp_def] using nodup
  · intro d
    simpa [es,move,List.filterMap_map,Function.comp_def,cells] using sides d
  · intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    change (∃ b, Valid m.heap _ _ b e.group.owners) ∧ Backlinks m.heap _ e.group.owners ∧ _ ∧ _
    rw [ownerEq he]
    obtain ⟨va,bl,par,flag⟩ := s.refs _ (inSource he)
    exact ⟨va,bl,par,by simpa [move,markWord,seen he] using flag⟩
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    exact s.separate _ (inSource he)
  · intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    exact s.privateHeaders _ (inSource he)

end DCH.Merger.Physical.SharedHandle.Creation
