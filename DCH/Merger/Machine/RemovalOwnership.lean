module

public import DCH.Merger.Machine.RemovalModel
import Mathlib.Tactic

/-! The registered packet, the removed occurrence, and all unaffected
coordinates determine the new ownership record of each locator. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource.RemovalModel
open PointerMachine FingerTree.Code SourceSplice SharedHandle Alignment Creation Register
open scoped Classical

variable {d : Bool} {s m n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    {pre : List Cell} {old : Cell} {post xs : List Cell} {ids : Cell→ℕ} {pkt : List (Point×ℕ)}
local notation "Ctx" => Context d s m n I dir l r A B es pre old post xs ids pkt

theorem Context.changed (c : Ctx) : c.chain d=pre++xs++post := by simp [Context.chain,RemovalModel.chain]
theorem Context.unchanged (c : Ctx) : c.chain (!d)=cells (!d) A B := by cases d <;> rfl

theorem Context.source_cell (c : Ctx) (v : Cell) : (c.src v).map Old.cell=Partners.partner v.point (cells (!d) A B) := by
  simp [Context.src,oldAt,Option.map_map,Function.comp_def]

theorem Context.owner_fresh (c : Ctx) {v : Cell} (hv : v∈xs) :
    occurrences c.A' c.B' v.point=owners d v ((c.src v).map Old.cell) := by
  have same : (occurrences c.A' c.B' v.point).atSide d=some v := by
    rw [occurrence_side,c.cellSide];exact partner_eq (c.ordered d) (c.inserted hv)
  have other : (occurrences c.A' c.B' v.point).atSide (!d)=(c.src v).map Old.cell := by
    rw [occurrence_side,c.cellSide,c.unchanged,c.source_cell]
  cases d <;> first | exact congrArg₂ Owners.mk same other | exact congrArg₂ Owners.mk other same

theorem Context.old_member (c : Ctx) : old∈cells d A B := c.split ▸ List.mem_append_right _ List.mem_cons_self

theorem Context.removed_absent (c : Ctx) : old.point∉(c.chain d).map Cell.point := by
  have prior := c.input.ready.order d
  rw [c.split] at prior
  have preMiss : old.point∉pre.map Cell.point := by
    rintro m;obtain ⟨q,hq,eq⟩ := List.mem_map.mp m
    exact ((List.pairwise_append.mp prior).2.2 q hq old List.mem_cons_self).ne (congrArg Prod.fst eq)
  have postMiss : old.point∉post.map Cell.point := by
    rintro m;obtain ⟨q,hq,eq⟩ := List.mem_map.mp m
    exact ((List.pairwise_cons.mp (List.pairwise_append.mp prior).2.1).1 q hq).ne (congrArg Prod.fst eq.symm)
  simpa [c.changed,List.map_append,preMiss,postMiss] using c.gone

theorem Context.owner_removed (c : Ctx) : occurrences c.A' c.B' old.point=(occurrences A B old.point).replace d none := by
  have same : (occurrences c.A' c.B' old.point).atSide d=none := by
    rw [occurrence_side,c.cellSide];exact partner_absent.mpr c.removed_absent
  have other : (occurrences c.A' c.B' old.point).atSide (!d)=(occurrences A B old.point).atSide (!d) := by
    rw [occurrence_side,occurrence_side,c.cellSide,c.unchanged]
  cases d <;> first | exact congrArg₂ Owners.mk same other | exact congrArg₂ Owners.mk other same

theorem Context.owner_same (c : Ctx) {p : Point} (ne : p≠old.point) (outside : p∉xs.map Cell.point) :
    occurrences c.A' c.B' p=occurrences A B p := by
  have miss := partner_absent.mpr outside
  have edited : Partners.partner p (c.chain d)=Partners.partner p (cells d A B) := by
    rw [c.changed,c.split]
    unfold Partners.partner at *
    simp [List.find?_append,List.find?,ne.symm,miss]
  have same : (occurrences c.A' c.B' p).atSide d=(occurrences A B p).atSide d := by
    rw [occurrence_side,occurrence_side,c.cellSide,edited]
  have other : (occurrences c.A' c.B' p).atSide (!d)=(occurrences A B p).atSide (!d) := by
    rw [occurrence_side,occurrence_side,c.cellSide,c.unchanged]
  cases d <;> first | exact congrArg₂ Owners.mk same other | exact congrArg₂ Owners.mk other same

theorem Context.insert_origin (c : Ctx) {p : Point} (hp : p∈(c.A'++c.B').map Cell.point) (fresh : p∉(A++B).map Cell.point) :
    ∃ v∈xs,v.point=p := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  exact ⟨v,(c.new_or_old hv).resolve_right (fun old_ => fresh (List.mem_map_of_mem old_)),rfl⟩

theorem Context.fresh_source (c : Ctx) {v : Cell} (new_ : v.point∉(A++B).map Cell.point) : c.src v=none := by
  have miss : v.point∉(cells (!d) A B).map Cell.point := by
    rintro h;obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
    exact new_ (eq ▸ List.mem_map_of_mem (Retained.side_in hq))
  simp [Context.src,oldAt,partner_absent.mpr miss]

end DCH.Merger.Physical.TwoSource.RemovalModel
