module

public import DCH.Parametric.TraceLegality
public import DCH.Parametric.ReportWork
import Mathlib.Tactic

/-! On one mixed sequence of actual public operations, the work spent
outside the charged secondary calls is the primary cost plus a linear
pass over the reported line occurrences. Every retired block header,
even from an empty historical slot, is included. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Dynamic
open Kinetic Tournament IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

theorem CostTrace.call_count {s : Dynamic hs A hp point tag j} {ps d cs w prim} (r : CostTrace s ps d cs w prim) :
    cs.length+(s.outer.store.views s.outer.valid).length≤2*(ps.length+d) := by
  induction r with
  | start => rfl
  | @add s ps d cs w c prev p big room fresh tk ih =>
    let f := s.outer
    let z := f.add p big room fresh
    have ⟨bal,split⟩ := add_slots f p big room fresh
    change fanins z.data.joins+(z.after.store.views z.after.valid).length=(f.store.views f.valid).length+1+z.data.joins.length at bal
    change 2*z.data.joins.length≤fanins z.data.joins at split
    change (cs++z.data.calls tag).length+(z.after.store.views z.after.valid).length≤2*((ps++[p]).length+d)
    simp only [List.length_append,Added.calls,List.length_cons,List.length_map,List.length_nil]
    change cs.length+(f.store.views f.valid).length≤_ at ih; omega
  | @erase s ps d cs w b prev i c lookup alive big mon ih =>
    let f := s.outer
    let z := f.erase i c lookup alive big mon
    have same : (z.after.store.views z.after.valid).length=(f.store.views f.valid).length := by
      change (z.after.epoch.head.ranks.flatten.map _).length=(f.epoch.head.ranks.flatten.map _).length
      simp only [List.length_map,z.ranks]
    change (cs++z.data.calls tag).length+(z.after.store.views z.after.valid).length≤2*(ps.length+(d+1))
    have two : (z.data.calls tag).length≤2 := by cases e : z.data.patch <;> simp [Removed.calls,e]
    rw [same,List.length_append]; change cs.length+(f.store.views f.valid).length≤_ at ih; omega

theorem CostTrace.account {s : Dynamic hs A hp point tag j} {ps d cs w prim} (r : CostTrace s ps d cs w prim) :
    let actual := (SecondaryCall.run hp point tag j (Maintenance.start hp) cs).time
    w+10*(s.outer.store.views s.outer.valid).length≤prim+actual+
      17*(cs.map (SecondaryCall.volume tag)).sum+14*ps.length+4*d := by
  induction r with
  | start => rfl
  | @add s ps d cs w c prev p big room fresh tk ih =>
    let f := s.outer
    let z := f.add p big room fresh
    let outerTime := (f.store.add hs (degree j) (rankBudget j) p).time
    let innerTime := (applyAdded hp point tag (degree j) s.index z.data).time
    let v := (cs.map (SecondaryCall.volume tag)).sum
    let before := (f.store.views f.valid).length
    let after_ := (z.after.store.views z.after.valid).length
    have next : (s.insert p big room fresh tk).time=outerTime+innerTime := rfl
    have extra := z.data.extra hp point tag j s.index
    have bounds := add_slots f p big room fresh
    change fanins z.data.joins+after_=before+1+z.data.joins.length ∧ 2*z.data.joins.length≤fanins z.data.joins at bounds
    change innerTime≤_+17*z.data.volume+2*fanins z.data.joins+6*z.data.joins.length+4 at extra
    change w+10*before≤c+(SecondaryCall.run hp point tag j (Maintenance.start hp) cs).time+17*v+14*ps.length+4*d at ih
    change w+(s.insert p big room fresh tk).time+10*after_≤c+outerTime+
      (SecondaryCall.run hp point tag j (Maintenance.start hp) (cs++z.data.calls tag)).time+17*((cs++z.data.calls tag).map _).sum+14*(ps++[p]).length+4*d
    rw [next,SecondaryCall.run_append,prev.index,List.map_append,List.sum_append,(z.data.measures tag).2.1,List.length_append]
    change _≤c+outerTime+((SecondaryCall.run hp point tag j (Maintenance.start hp) cs).time+
      (SecondaryCall.run hp point tag j s.index (z.data.calls tag)).time)+17*(v+z.data.volume)+14*(ps.length+1)+4*d
    omega
  | @erase s ps d cs w b prev i c lookup alive big mon ih =>
    let f := s.outer
    let z := f.erase i c lookup alive big mon
    let outerTime := (f.store.remove hs (rankBudget j) f.epoch.valid.2.2 i).time
    let innerTime := (applyRemoved hp point tag (degree j) s.index z.data).time
    let v := (cs.map (SecondaryCall.volume tag)).sum
    let before := (f.store.views f.valid).length
    have same : (z.after.store.views z.after.valid).length=before := by
      change (z.after.epoch.head.ranks.flatten.map _).length=(f.epoch.head.ranks.flatten.map _).length
      simp only [List.length_map,z.ranks]
    have extra := z.data.extra hp point tag j s.index
    change innerTime≤_+17*z.data.volume+4 at extra
    change w+10*before≤b+(SecondaryCall.run hp point tag j (Maintenance.start hp) cs).time+17*v+14*ps.length+4*d at ih
    change w+(outerTime+innerTime)+10*(z.after.store.views z.after.valid).length≤b+outerTime+
      (SecondaryCall.run hp point tag j (Maintenance.start hp) (cs++z.data.calls tag)).time+
      17*((cs++z.data.calls tag).map _).sum+14*ps.length+4*(d+1)
    rw [same,SecondaryCall.run_append,prev.index,List.map_append,List.sum_append,(z.data.measures tag).2.1]
    change _≤b+outerTime+((SecondaryCall.run hp point tag j (Maintenance.start hp) cs).time+
      (SecondaryCall.run hp point tag j s.index (z.data.calls tag)).time)+17*(v+z.data.volume)+14*ps.length+4*(d+1)
    omega

theorem CostTrace.work {s : Dynamic hs A hp point tag j} {ps d cs w prim} (r : CostTrace s ps d cs w prim) :
    w ≤ prim+(SecondaryCall.run hp point tag j (Maintenance.start hp) cs).time+
      17*(cs.map (SecondaryCall.volume tag)).sum+14*ps.length+4*d :=
  (Nat.le_add_right ..).trans r.account

theorem CostTrace.primary_paid {s : Dynamic hs A hp point tag j} {ps d cs w prim} (r : CostTrace s ps d cs w prim) :
    prim+s.outer.timeBank ≤ ps.length*Frame.addFee hs A j+d*Frame.eraseFee hs A j := by
  induction r with
  | start base => simpa only [empty,List.length_nil,Nat.zero_mul,Nat.zero_add] using (Frame.empty_banks hs A j base).1.le
  | @add s ps d cs w c prev p big room fresh tk ih =>
    let f := s.outer
    let z := f.add p big room fresh
    have one := z.work
    change c+(f.store.add hs (degree j) (rankBudget j) p).time+z.after.timeBank ≤ _ at ⊢
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_mul,Nat.one_mul]
    change c+f.timeBank≤_ at ih; omega
  | @erase s ps d cs w b prev i c lookup alive big mon ih =>
    let f := s.outer
    let z := f.erase i c lookup alive big mon
    have one := z.work
    change b+(f.store.remove hs (rankBudget j) f.epoch.valid.2.2 i).time+z.after.timeBank ≤ _ at ⊢
    rw [Nat.add_mul,Nat.one_mul]; change b+f.timeBank≤_ at ih; omega

end DCH.Parametric.Outer.Catalog.Dynamic
