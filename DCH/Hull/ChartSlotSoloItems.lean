module

public import DCH.Hull.ChartSlotSoloModel
import Mathlib.Tactic

/-! Deleting the singleton removes exactly one coordinate from the locator map. All remaining handles belong to the unchanged source and retain their addresses. -/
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

namespace Model

theorem kept : e∈q.survivors ↔ e∈q.es ∧ e.group.primary.point≠q.p := by
  simp [survivors]

theorem owner (old : q.Ready H) {side}
    (he : e∈q.es) (occ : e.group.owners.atSide side=some x) :
    x∈cells side q.A q.B ∧ x.point=e.group.primary.point := by
  obtain ⟨_,valid⟩ := (old.refs e he).1
  exact ⟨by rw [cells,←old.side side];exact List.mem_filterMap.mpr ⟨e,he,occ⟩,(valid.rows _ _ occ).1⟩

theorem origin (old : q.Ready H) (mem : e∈q.survivors) :
    ∃x∈q.siblings,e.group.owners.atSide (!q.right)=some x ∧
      x.point=e.group.primary.point ∧ e.group.primary.point∈q.after_ := by
  obtain ⟨he,ne⟩ := kept.mp mem
  obtain ⟨_,valid⟩ := (old.refs e he).1
  obtain ⟨k,x,occ,_⟩ := valid.owned
  obtain ⟨hx,pt⟩ := owner old he occ
  by_cases same : k=q.right
  · subst k
    have h := List.mem_map_of_mem (f:=Cell.point) hx
    change _∈q.erased.map Cell.point at h
    rw [q.removed old,pt] at h; exact (ne (List.mem_singleton.mp h)).elim
  · have eq : k=(!q.right) := (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ same
    subst k
    exact ⟨x,hx,occ,pt,by rw [←q.others old,←pt];exact List.mem_map_of_mem hx⟩

theorem indexed (old : q.Ready H) (hx : x∈q.siblings) :
    ∃e∈q.survivors,e.group.owners.atSide (!q.right)=some x ∧ x.point=e.group.primary.point ∧
      q.loc x.point=e.addr := by
  obtain ⟨e,he,occ,pt,eq⟩ := old.members (d:=!q.right) hx
  exact ⟨e,kept.mpr ⟨he,pt ▸ q.survives old hx⟩,occ,pt,eq⟩

theorem subset : List.Sublist q.survivors q.es := List.filter_sublist

theorem points (old : q.Ready H) : (q.survivors.map fun e => e.group.primary.point).Nodup :=
  old.points.sublist (subset.map _)

theorem stable (old : q.Ready H) (mem : p∈q.after_) : locate q.survivors p=q.loc p := by
  rw [←q.others old] at mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  obtain ⟨e,he,_,pt,eq⟩ := indexed old hx
  rw [eq,pt]
  exact locate_mem (points old) he

theorem source (old : q.Ready H) (d : Bool) :
    q.survivors.filterMap (fun e => e.group.owners.atSide d)=if d then q.outB else q.outA := by
  have condition (e : Item) (he : e∈q.es) (x : Cell) (occ : e.group.owners.atSide d=some x) :
      e.group.primary.point=q.p ↔ d=q.right := by
    obtain ⟨hx,pt⟩ := owner old he occ
    by_cases eq : d=q.right
    · subst d
      have h := List.mem_map_of_mem (f:=Cell.point) hx
      change _∈q.erased.map Cell.point at h
      rw [q.removed old,pt] at h
      exact iff_of_true (List.mem_singleton.mp h) rfl
    · have diff : d=(!q.right) := (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ eq
      rw [diff] at hx
      exact iff_of_false (pt ▸ q.survives old hx) eq
  let pick := fun e : Item => e.group.owners.atSide d
  have select (es : List Item) (incl : es⊆q.es) :
      (es.filter fun e => decide (e.group.primary.point≠q.p)).filterMap pick =
        if d=q.right then [] else es.filterMap pick := by
    induction es with
    | nil => simp
    | cons e es ih =>
      have rest := ih (fun _ h => incl (.tail _ h))
      have head := condition e (incl List.mem_cons_self)
      rw [List.filter_cons]
      cases occ : pick e with
      | none =>
        split <;> simp only [List.filterMap_cons,occ,rest]
      | some x =>
        have law := head _ occ
        by_cases eq : d=q.right
        · rw [ite_eq_right (by simp [law,eq]),rest,ite_eq_left eq,ite_eq_left eq]
        · rw [ite_eq_left (by simp [law,eq]),List.filterMap_cons,List.filterMap_cons,rest,
            ite_eq_right eq,ite_eq_right eq]
  rw [survivors,select _ (by exact fun _ h => h)]
  unfold pick
  rw [old.side d]
  cases d <;> cases eq : q.right <;> simp [outA,outB,eq]

end Model

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
