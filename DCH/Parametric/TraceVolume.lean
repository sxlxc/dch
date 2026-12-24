module

public import DCH.Parametric.ReportVolume

/-! The line-edit streams of the outer hierarchy have total size
O(N h), including short-lived intermediate chunks and all addressed
deletion repairs. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

theorem erase_volume (f : Frame hs A j) (i : Address) (c : Cell (epochHeight j)) (lookup : f.epoch.head.directory.cells i=some c)
    (alive : c.live=true) (big : 256≤j) (mon : Monotone D) :
    let z := f.erase i c lookup alive big mon
    z.data.volume+z.after.load ≤ f.load+4*rankBudget j*z.data.issues := by
  let h := rankBudget j
  let z := f.erase i c lookup alive big mon
  let t := f.chunks.get c.slot
  let S := (f.epoch.head.blocks.get c.slot).lines
  let slots := f.epoch.head.ranks.flatten
  let value (v : Tree) := lineCount (sequence v)
  have mem : c.line ∈ S := (f.epoch.valid.2.2.points _ _).2 ⟨i,c,lookup,rfl,alive,rfl⟩
  have active : c.slot ∈ slots := by
    by_contra absent
    have vacant := f.epoch.valid.1.unused _ absent
    have e : S=∅ := by change (BlockState.primary hs).lines (f.epoch.shadow.layer.blocks.get c.slot)=∅; rw [vacant,(BlockState.primary hs).empty_set]
    exact Finset.notMem_empty _ (e ▸ mem)
  have read (r) : z.after.chunks.get r=if r=c.slot then (z.data.patch.map Patch.tree).getD (f.chunks.get r) else f.chunks.get r := by
    change z.after.store.chunks.get r=_
    rw [←z.updated,erase_layout hs f.store h f.epoch.valid.2.2 i z.data z.returned,z.slot]; rfl
  have account := single_change value z.after.chunks.get f.chunks.get c.slot slots active (List.nodup_append.mp f.epoch.valid.1.distinct).1
    (fun r ne => (read r).trans (ite_eq_right ne))
  have liveEq : z.after.load+value t=f.load+value (z.after.chunks.get c.slot) := by
    change treeLoad (z.after.epoch.head.ranks.flatten.map z.after.chunks.get)+_=_
    rw [z.ranks]; exact account
  have pos : 0<h := Nat.add_pos_left (by decide) _
  have origin := (remove_origin hs f.store h f.epoch.valid.2.2 i z.data z.returned).2.2.1
  cases seen : z.data.primary.hit with
  | false =>
    have none_ : z.data.patch=none := by simpa only [seen,Bool.false_eq_true,ite_false] using origin
    have same : z.after.chunks.get c.slot=t := by simp [read,none_,t]
    rw [same] at liveEq
    change z.data.volume+z.after.load ≤ f.load+4*h*z.data.issues
    simp only [Removed.volume,Removed.issues,none_,Option.map_none,Option.getD_none,Nat.zero_add,Nat.mul_zero,Nat.add_zero]; omega
  | true =>
    let pat := (update t f.fresh h c.line z.data.primary.exposed).ret
    have yes : z.data.patch=some pat := by
      change z.data.patch=some (update (f.store.chunks.get c.slot) f.store.fresh h c.line z.data.primary.exposed).ret
      simpa only [seen,ite_true,z.slot,z.line] using origin
    have after_ : z.after.chunks.get c.slot=pat.tree := by simp [read,yes]
    obtain ⟨valid,⟨l,r,before,after,_,_⟩,_⟩ := update_ok t S h f.fresh pos (f.valid c.slot) c.line (z.hit.mp seen) z.data.primary.exposed z.exposed
    change sequence pat.tree=l++pat.born++r at after; change sequence t=l++pat.retired++r at before
    have grow : lineCount pat.born ≤ 2*h*pat.born.length := packed_lines h _ (fun p m =>
      (valid.2 p.points (List.mem_map_of_mem (after ▸ List.mem_append_left _ (List.mem_append_right _ m)))).2.1)
    have localEq : lineCount (sequence pat.tree)+lineCount pat.retired=lineCount (sequence t)+lineCount pat.born := by
      simp only [after,before,lineCount,List.flatMap_append,List.length_append]; omega
    rw [after_] at liveEq
    change z.after.load+lineCount (sequence t)=f.load+lineCount (sequence pat.tree) at liveEq
    change z.data.volume+z.after.load ≤ f.load+4*h*z.data.issues
    simp only [Removed.volume,Removed.issues,yes,Option.map_some,Option.getD_some]
    nlinarith only [liveEq,localEq,grow]

namespace Dynamic
/-- Accumulate retired and born vertex entries from the public receipts. -/
inductive VolumeTrace : Dynamic hs A hp point tag j → ℕ → ℕ → ℕ → ℕ → Prop
  | start (base : ℕ) : VolumeTrace (empty hs A hp point tag j base) 0 0 0 0
  | add {s : Dynamic hs A hp point tag j} {n d k v} (prior : VolumeTrace s n d k v) (p : Point)
      (big : 256≤j) (room : s.outer.epoch.count+1≤2^(j+1)) (fresh : p ∉ s.outer.epoch.lines) (ticket : point (tag p)=p) :
      VolumeTrace (s.insert p big room fresh ticket).ret (n+1) d (k+(s.outer.add p big room fresh).data.issues) (v+(s.outer.add p big room fresh).data.volume)
  | erase {s : Dynamic hs A hp point tag j} {n d k v} (prior : VolumeTrace s n d k v) (i : Address) (c : Cell (epochHeight j))
      (lookup : s.outer.epoch.head.directory.cells i=some c) (live : c.live=true) (big : 256≤j) (mon : Monotone D) :
      VolumeTrace (s.erase i c lookup live big mon).ret n (d+1) (k+(s.outer.erase i c lookup live big mon).data.issues) (v+(s.outer.erase i c lookup live big mon).data.volume)

theorem VolumeTrace.entries {s : Dynamic hs A hp point tag j} {n d k v} (run : VolumeTrace s n d k v) :
    Reach s n d k ∧ v+s.outer.load≤4*rankBudget j*k := by
  induction run with
  | start base => exact ⟨.start base,le_rfl⟩
  | @add s n d k v prior p big room fresh ticket ih =>
    let z := s.outer.add p big room fresh
    have one := add_volume s.outer p big room fresh
    change z.data.volume+z.after.load ≤ s.outer.load+4*rankBudget j*z.data.issues at one
    obtain ⟨reach,old⟩ := ih
    exact ⟨.add reach p big room fresh ticket,by change v+z.data.volume+z.after.load ≤ 4*rankBudget j*(k+z.data.issues);rw [Nat.mul_add];omega⟩
  | @erase s n d k v prior i c lookup alive big mon ih =>
    let z := s.outer.erase i c lookup alive big mon
    have one := erase_volume s.outer i c lookup alive big mon
    change z.data.volume+z.after.load ≤ s.outer.load+4*rankBudget j*z.data.issues at one
    obtain ⟨reach,old⟩ := ih
    exact ⟨.erase reach i c lookup alive big mon,by change v+z.data.volume+z.after.load ≤ 4*rankBudget j*(k+z.data.issues);rw [Nat.mul_add];omega⟩

theorem VolumeTrace.linear {s : Dynamic hs A hp point tag j} {n d k v} (run : VolumeTrace s n d k v) :
    v ≤ 56*n*rankBudget j := by
  obtain ⟨reach,load⟩ := run.entries
  obtain ⟨_,cards,_,bank⟩ := reach.counts
  have kt : k*rankBudget j ≤ (n+d)*(7*rankBudget j) := (Nat.le_add_right ..).trans bank
  have dBound := Nat.mul_le_mul_right (7*rankBudget j) (show n+d≤2*n by omega)
  nlinarith only [load,kt,dBound,Nat.zero_le s.outer.load]

end Dynamic
end DCH.Parametric.Outer.Catalog
