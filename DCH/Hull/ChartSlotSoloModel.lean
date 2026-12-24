module

public import DCH.Hull.ChartSlotWireCacheIssue
import Mathlib.Tactic

/-! One child disappears. The other source is already sorted. Its previously hidden interval is exactly the ordered output of this Replace. -/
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


structure Model where
  p : Point
  right : Bool
  other : Finset Point
  separate : p∉other
  hit : p∈UpperChain ({p}∪other)
  dir : ℕ
  l : ℕ
  r : ℕ
  A : List Cell
  B : List Cell
  es : List Item
  regs : FingerTree.Code.Registers

namespace Model
variable (q : Model)
def input := Descent.input q.p q.right q.other
def output := inputsAt q.right ∅ q.other
def before := UpperChain ({q.p}∪q.other)
def after_ := UpperChain q.other
def revealed := newlyVisible ({q.p}∪q.other) q.other
def siblings := cells (!q.right) q.A q.B
def erased := cells q.right q.A q.B
def keep := headers q.l q.r (!q.right)
def clear := headers q.l q.r q.right
def outA : List Cell := if q.right then q.A else []
def outB : List Cell := if q.right then [] else q.B
def survivors := q.es.filter fun e => decide (e.group.primary.point≠q.p)
def loc := locate q.es
abbrev Ready (H : Rows 9) := Merger.Physical.SharedHandle.Creation.Ready
  ⟨q.regs,H⟩ q.input q.dir q.l q.r q.A q.B q.es
abbrev Next (K : Rows 9) := Merger.Physical.SharedHandle.Creation.Ready
  ⟨q.regs,K⟩ q.output q.dir q.l q.r q.outA q.outB q.survivors

theorem legal : Merger.LegalReplace q.input q.right q.p [] := (Descent.single_legal q.hit).1
theorem replacement : q.input.replace q.right q.p []=q.output := (Descent.single_legal q.hit).2
theorem report : q.input.report q.output=q.revealed := by
  rw [←q.replacement];exact Descent.report_single q.hit
theorem visible : q.input.visible=q.before := inputsAt_visible ..
theorem shown : q.output.visible=q.after_ := by simp [output,after_]
theorem split {L R} (src : q.before=L++q.p::R) :
    q.after_=L++q.revealed++R := by
  have rem : Removal (fun _ => true) ({q.p}∪q.other) q.other q.p := by
    refine ⟨Finset.subset_union_right,q.separate,?_⟩
    intro a ha ne _
    exact (Finset.mem_union.mp ha).resolve_left (fun h => ne (Finset.mem_singleton.mp h))
  exact rem.splice src

theorem others (old : q.Ready H) : q.siblings.map Cell.point=q.after_ := by
  rw [siblings,old.side_points]
  cases dir : q.right <;> simp [input,Descent.input,inputsAt,Merger.Inputs.side,dir,after_]

theorem removed (old : q.Ready H) : q.erased.map Cell.point=[q.p] := by
  rw [erased,old.side_points]
  cases dir : q.right <;>
    simp [input,Descent.input,inputsAt,Merger.Inputs.side,dir,Kinetic.BlockState.singleton_chain]

theorem survives (old : q.Ready H) (mem : x∈q.siblings) : x.point≠q.p := by
  have hit : x.point∈q.after_ := (q.others old) ▸ List.mem_map_of_mem mem
  exact fun eq => q.separate (eq ▸ upperVertices_subset _ (mem_upperChain.mp hit))

theorem smaller : q.outA++q.outB=q.siblings := by
  cases dir : q.right <;> simp [outA,outB,siblings,cells,dir]

theorem sub : List.Sublist q.siblings (q.A++q.B) := by
  cases dir : q.right <;> simp [siblings,cells,dir]

theorem thread (old : q.Ready H) : Thread H q.keep q.siblings := by
  unfold keep siblings
  cases q.right
  · exact old.roots.rightSource
  · exact old.roots.leftSource

theorem cut (old : q.Ready H) : Thread H q.clear q.erased := by
  unfold clear erased
  cases q.right
  · exact old.roots.leftSource
  · exact old.roots.rightSource

theorem different (old : q.Ready H) : q.keep≠q.clear := by
  intro eq
  have gone := q.removed old
  have ptr := Wire.thread_head (q.thread old)
  rw [eq,Wire.thread_head (q.cut old)] at ptr
  have dis : (q.erased.map Cell.addr).Disjoint (q.siblings.map Cell.addr) := by
    have all_ := old.shells
    rw [addresses,List.map_append,List.nodup_append] at all_
    unfold erased siblings
    cases q.right
    · exact fun a ha hb => all_.2.2 a ha a hb rfl
    · exact fun a ha hb => all_.2.2 a hb a ha rfl
  cases hx : q.erased with
  | nil => simp [hx] at gone
  | cons x xs =>
    cases hy : q.siblings with
    | nil => rw [hx,hy] at ptr;cases ptr
    | cons y ys =>
      rw [hx,hy] at ptr dis
      have id_ : y.addr=x.addr := Word.ptr.inj (Option.some.inj ptr.symm)
      exact dis (List.mem_map_of_mem List.mem_cons_self)
        (id_ ▸ List.mem_map_of_mem List.mem_cons_self)
end Model

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
