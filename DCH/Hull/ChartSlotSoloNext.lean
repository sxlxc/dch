module

public import DCH.Hull.ChartSlotSoloFrame
import Mathlib.Tactic

/-! The concrete writes leave a reusable two-source state with every visible address still valid. No rebuilding, readback or relabeling is used for the surviving table. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.SharedHandle.Retained (read_live)
namespace Model

theorem updated_thread (old : q.Ready H) (post : Edited q H K) (side : Bool) :
    Thread K (headers q.l q.r side) (cells side q.outA q.outB) := by
  by_cases eq : side=q.right
  · subst side
    have nil_ : cells q.right q.outA q.outB=[] := by
      cases eq : q.right <;> simp [outA,outB,cells,eq]
    rw [nil_]
    exact ⟨⟨post.front,trivial⟩,⟨post.back,trivial⟩,by simp,trivial⟩
  have diff : side=(!q.right) := (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ eq
  have same : cells side q.outA q.outB=q.siblings := by
    rw [diff];cases e : q.right <;> simp [outA,outB,siblings,cells,e]
  rw [same,diff]
  exact retained old post.toFrame

theorem successor (old : q.Ready H) (post : Edited q H K) : q.Next K := by
  have both : List.Sublist (q.outA++q.outB) (q.A++q.B) := q.smaller.symm ▸ q.sub
  have roots := directory old post.toFrame
  have empty : UpperChain ∅=[] := List.eq_nil_iff_forall_not_mem.mpr (fun a ha =>
    Finset.notMem_empty a (upperVertices_subset _ (mem_upperChain.mp ha)))
  have left_ : q.outA.map Cell.point=q.output.left := by
    have left := old.left
    cases eq : q.right <;>
      simp [outA,output,inputsAt,eq,empty,input,Descent.input] at left ⊢
    exact left
  have right_ : q.outB.map Cell.point=q.output.right := by
    have right := old.right
    cases eq : q.right <;>
      simp [outB,output,inputsAt,eq,empty,input,Descent.input] at right ⊢
    exact right
  refine ⟨q.replacement ▸ q.legal.result,⟨old.roots.current,roots.header false,roots.header true,
    updated_thread old post false,updated_thread old post true⟩,roots,left_,right_,
    old.shells.sublist (both.map _),old.handles.sublist (subset.map _),points old,source old,?_,?_,?_,
    fun e he => old.privateHeaders e (kept.mp he).1⟩
  · intro e he
    have mem := (kept.mp he).1
    obtain ⟨_,_,_,_,shown⟩ := origin old he
    obtain ⟨⟨b,v⟩,back,owner_,_⟩ := old.refs _ mem
    have name : q.loc e.group.primary.point=e.addr := locate_mem old.points mem
    have notHeader : e.addr≠q.clear := by
      unfold clear
      cases q.right
      · exact (old.privateHeaders _ mem).1
      · exact (old.privateHeaders _ mem).2.1
    have hand (f : Fin 9) (ne : f≠2) := post.same _ (read_live v.primary) f (.inl notHeader) (.inr ne)
    have prior {d z} (occ : e.group.owners.atSide d=some z) : z∈q.A++q.B :=
      Merger.Physical.SharedHandle.Retained.side_in (owner old mem occ).1
    refine ⟨⟨b,⟨⟨(hand _ (by decide)).trans v.primary,
      fun d => (hand _ (by cases d <;> decide)).trans (v.shell d)⟩,v.owned,
      fun d z occ => ⟨(v.rows d z occ).1,payload old post.toFrame (prior occ)⟩⟩⟩,
      fun d z occ => (post.same _ (read_live (back d z occ)) _ (.inr (by decide))
        (.inl (shell old (prior occ)).2.1)).trans (back d z occ),
      (hand _ (by decide)).trans owner_,?_⟩
    rw [Merger.Physical.SharedHandle.Creation.markWord,q.shown,ite_eq_left shown,stable old shown]
    rw [←name]
    exact post.marked _ shown
  · intro i hi hit
    exact old.reserved hi ((List.mem_append.mp hit).elim
      (fun h => List.mem_append_left _ ((both.map _).subset h))
      (fun h => List.mem_append_right _ ((both.map _).subset h)))
  · exact fun _ hi hx => old.separate ((subset.map _).subset hi) ((both.map _).subset hx)

end Model

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
