module

public import DCH.Parametric.StageErase
import Mathlib.Tactic

/-! A deletion changes exactly one live primary slot. The views carry
the full line sets as well as the named envelopes. A visible deletion
has the same two exterior payload lists before and after its edit. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

inductive EraseWindow {h} (old fresh : View h) : Option Patch → Prop where
  | hidden (same : fresh.payloads=old.payloads) : EraseWindow old fresh none
  | visible (pat : Patch) (left right : List Payload)
      (before : old.payloads=left++patchOld pat++right)
      (after_ : fresh.payloads=left++patchNew pat++right) : EraseWindow old fresh (some pat)

theorem erase_stages {σ ops rep φ C H D j} {hs : Merger.Spec (σ:=σ) ops rep φ C} {A : Instance H D}
    (f : Frame hs A j) (i : Address) (c : Cell (epochHeight j)) (lookup : f.epoch.head.directory.cells i=some c)
    (alive : c.live=true) (big : 256≤j) (mon : Monotone D) :
    let z := f.erase i c lookup alive big mon
    let old := f.store.view f.valid c.slot
    let fresh := z.after.store.view z.after.valid c.slot
    ∃ frame : List (View (rankBudget j)), (f.store.views f.valid).Perm (old::frame) ∧
      (z.after.store.views z.after.valid).Perm (fresh::frame) ∧ c.line ∈ old.lines ∧
      fresh.lines=old.lines.erase c.line ∧ EraseWindow old fresh z.data.patch := by
  let h := rankBudget j
  let z := f.erase i c lookup alive big mon
  let old := f.store.view f.valid c.slot
  let fresh := z.after.store.view z.after.valid c.slot
  let slots := f.epoch.head.ranks.flatten
  let keep := slots.erase c.slot
  let frame := keep.map (f.store.view f.valid)
  have member : c.line ∈ old.lines := (f.epoch.valid.2.2.points _ _).2 ⟨i,c,lookup,rfl,alive,rfl⟩
  have used : c.slot ∈ slots := by
    by_contra absent
    have vacant := f.epoch.valid.1.unused _ absent
    have e : old.lines=∅ := by change (BlockState.primary hs).lines (f.epoch.shadow.layer.blocks.get c.slot)=∅; rw [vacant,(BlockState.primary hs).empty_set]
    exact Finset.notMem_empty _ (e ▸ member)
  have perm : slots.Perm (c.slot::keep) := List.perm_cons_erase used
  have projection := erase_layout hs f.store h f.epoch.valid.2.2 i z.data z.returned
  have tree (r) : z.after.chunks.get r=if r=c.slot then (z.data.patch.map Patch.tree).getD (f.chunks.get r) else f.chunks.get r := by
    change z.after.store.chunks.get r=_
    rw [←z.updated,projection,z.slot]; rfl
  have unchanged : keep.map (z.after.store.view z.after.valid)=frame := by
    apply List.map_congr_left
    intro r m
    have off : r≠c.slot := fun e => (List.nodup_append.mp f.epoch.valid.1.distinct).1.not_mem_erase (e ▸ m)
    have one := (z.blocks r).trans (ite_eq_right off)
    have two := (tree r).trans (ite_eq_right off)
    have ext {u v : View h} (l : u.lines=v.lines) (t : u.tree=v.tree) : u=v := by
      cases u; cases v; congr
    exact ext one two
  have after_ : (z.after.store.views z.after.valid).Perm (fresh::frame) := by
    change (z.after.epoch.head.ranks.flatten.map (z.after.store.view z.after.valid)).Perm _
    rw [z.ranks,←unchanged]; exact perm.map (z.after.store.view z.after.valid)
  refine ⟨frame,perm.map (f.store.view f.valid),after_,member,(z.blocks c.slot).trans (ite_eq_left rfl),?_⟩
  have origin := (remove_origin hs f.store h f.epoch.valid.2.2 i z.data z.returned).2.2.1
  have selected : fresh.tree=(z.data.patch.map Patch.tree).getD old.tree := (tree c.slot).trans (ite_eq_left rfl)
  cases hit : z.data.primary.hit with
  | false =>
    have gone : z.data.patch=none := by simpa only [hit,Bool.false_eq_true,ite_false] using origin
    rw [gone]; apply EraseWindow.hidden
    change reports none none (sequence fresh.tree)=reports none none (sequence old.tree)
    rw [selected,gone]; rfl
  | true =>
    let pat := (update old.tree f.fresh h c.line z.data.primary.exposed).ret
    have exists_ : z.data.patch=some pat := by
      change z.data.patch=some (update (f.store.chunks.get c.slot) f.store.fresh h c.line z.data.primary.exposed).ret
      simpa only [hit,ite_true,z.slot,z.line] using origin
    obtain ⟨_,_,l,r,_,_,before,after_,_,_⟩ := exterior_reports old.tree old.lines h f.fresh (Nat.add_pos_left (by decide) _)
      old.valid c.line (z.hit.mp hit) z.data.primary.exposed z.exposed
    rw [exists_]; refine .visible pat l r before ?_
    have eq : fresh.tree=pat.tree := by simpa only [exists_,Option.map_some,Option.getD_some] using selected
    change reports none none (sequence fresh.tree)=_
    exact eq ▸ after_

end DCH.Parametric.Outer.Catalog
