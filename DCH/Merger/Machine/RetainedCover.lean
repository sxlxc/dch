module

public import DCH.Merger.Machine.RetainedState
import Mathlib.Tactic

/-! Collecting a transient input cannot leave an unused caller base or
union handle in the retained branch. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retained
open PointerMachine FingerTree.Code SourceSplice Alignment Register Creation
open scoped Classical

variable {s m n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {d : Bool} {old x : Cell} {b : ℕ} {c : Cell}
variable (st : Done s m n I dir l r A B es d old x b c)
include st

theorem Done.keys :
    let h := m.heap.keys.erase x.addr
    n.heap.keys=if Rebase.keepBase old x (guard (opposite d A B old)) then h else h.erase old.base := by
  rw [st.heap,finalHeap,st.choice]
  by_cases yes : Rebase.keepBase old x (guard (opposite d A B old)) <;>
    simp [resulting,Rebase.renew,yes,set_keys,Finmap.keys_erase]

theorem Done.covered {fs : List Item} (root : Ready n I dir l r (A.map (change old x)) (B.map (change old x)) fs)
    (ids : ∀ p∈(A.map (change old x)++B.map (change old x)).map Cell.point, locate fs p=locate es p)
    (before : Covered s.heap dir l r A B es) (packet : ∀ i∈m.heap.keys, i∈s.heap.keys ∨ i=x.addr ∨ i=x.base) :
    Covered n.heap dir l r (A.map (change old x)) (B.map (change old x)) fs := by
  let tr := change old x
  have live : old∈A++B := side_in st.mem
  have owned (z : Cell) (hz : z∈A++B) : (tr z).base∈((A.map tr++B.map tr).map Cell.base) := by
    rw [←List.map_append];exact List.mem_map_of_mem (f:=Cell.base) (List.mem_map_of_mem hz)
  have newBase : x.base∈((A.map tr++B.map tr).map Cell.base) := by simpa [tr,change,Rebase.withBase] using owned old live
  have val : ((A.map tr++B.map tr).map Cell.point)=(A++B).map Cell.point := by rw [←List.map_append];exact points_map ..
  have addr : ((A.map tr++B.map tr).map Cell.addr)=(A++B).map Cell.addr := by rw [←List.map_append];exact addrs_map ..
  intro i hi
  change i∈n.heap.keys at hi
  rw [st.keys] at hi
  have unm : i∈m.heap.keys.erase x.addr := by split at hi <;> first | exact hi | exact (Finset.mem_erase.mp hi).2
  have baseNew (z : Cell) (hz : z∈A++B) (eq : i=z.base) : i∈((A.map tr++B.map tr).map Cell.base) := by
    by_cases alter : z.addr=old.addr
    · have zold : z=old := List.inj_on_of_nodup_map st.ready.shells hz live alter
      subst z
      have kept : Rebase.keepBase old x (guard (opposite d A B old)) := by
        by_contra fail
        simp only [fail,ite_false] at hi; exact (Finset.mem_erase.mp hi).1 eq
      rcases kept with same|same
      · exact (eq.trans same) ▸ newBase
      · cases h : opposite d A B old with
        | none => simp [guard,h] at same
        | some y =>
          have yold : y.base=old.base := by simpa [guard,h] using same
          have mem : y∈cells (!d) A B := List.mem_of_find?_eq_some h
          have changed : (tr y).base=y.base := by simp [tr,change,other_apart st.ready st.mem h]
          exact (eq.trans (yold.symm.trans changed.symm)) ▸ owned y (side_in mem)
    · have same : (tr z).base=z.base := by simp [tr,change,alter]
      exact (eq.trans same.symm) ▸ owned z hz
  have idNew {e : Item} (he : e∈es) : e.addr∈fs.map Item.addr := by
    have hp := List.mem_map_of_mem (f:=Cell.point) (st.ready.primary_in he)
    obtain ⟨j,hj,_,id⟩ := root.item (val.symm ▸ hp)
    rw [ids _ (val.symm ▸ hp),locate_mem st.ready.points he] at id
    exact id ▸ List.mem_map_of_mem (f:=Item.addr) hj
  have cover : i∈[dir,l,r] ∨ i∈(A++B).map Cell.addr ∨ i∈(A.map tr++B.map tr).map Cell.base ∨ i∈fs.map Item.addr := by
    rcases packet _ (Finset.mem_erase.mp unm).2 with prior|shell|base_
    · have covered := List.mem_toFinset.mp (before prior)
      simp only [footprint,List.mem_cons,List.mem_append] at covered
      rcases covered with x|x|x|(al|bl)|ee
      · exact .inl (by simp [x])
      · exact .inl (by simp [x])
      · exact .inl (by simp [x])
      · exact .inr (.inl al)
      · obtain ⟨z,hz,ef⟩ := List.mem_map.mp bl;exact .inr (.inr (.inl (baseNew z hz ef.symm)))
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp ee;exact .inr (.inr (.inr (idNew he)))
    · exact False.elim ((Finset.mem_erase.mp unm).1 shell)
    · exact .inr (.inr (.inl (base_ ▸ newBase)))
  apply List.mem_toFinset.mpr
  change i∈dir::l::r::(((A.map tr++B.map tr).map Cell.addr)++((A.map tr++B.map tr).map Cell.base)++fs.map Item.addr)
  rw [addr]
  simpa only [List.mem_cons,List.not_mem_nil,or_false,List.mem_append,or_assoc] using cover

end DCH.Merger.Physical.SharedHandle.Retained
