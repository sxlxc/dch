module

public import DCH.Parametric.ErasureBudget
import Mathlib.Tactic

/-! One mixed fixed-epoch run of the actual outer and secondary
updates. It records the inserted coordinates, successful removals,
actual per-call journal, end-to-end work and the primary work. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Dynamic
open Kinetic Tournament IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

inductive CostTrace : Dynamic hs A hp point tag j → List Point → ℕ → List SecondaryCall → ℕ → ℕ → Prop
  | start (base : ℕ) : CostTrace (empty hs A hp point tag j base) [] 0 [] 0 0
  | add {s : Dynamic hs A hp point tag j} {ps d cs w primary} (prior : CostTrace s ps d cs w primary) (p : Point)
      (big : 256≤j) (room : s.outer.epoch.count+1≤2^(j+1)) (fresh : p ∉ s.outer.epoch.lines) (ticket : point (tag p)=p) :
      CostTrace (s.insert p big room fresh ticket).ret (ps++[p]) d
        (cs++(s.outer.add p big room fresh).data.calls tag) (w+(s.insert p big room fresh ticket).time)
        (primary+(s.outer.store.add hs (degree j) (rankBudget j) p).time)
  | erase {s : Dynamic hs A hp point tag j} {ps d cs w primary} (prior : CostTrace s ps d cs w primary) (i : Address) (c : Cell (epochHeight j))
      (lookup : s.outer.epoch.head.directory.cells i=some c) (live : c.live=true) (big : 256≤j) (mon : Monotone D) :
      CostTrace (s.erase i c lookup live big mon).ret ps (d+1)
        (cs++(s.outer.erase i c lookup live big mon).data.calls tag) (w+(s.erase i c lookup live big mon).time)
        (primary+(s.outer.store.remove hs (rankBudget j) s.outer.epoch.valid.2.2 i).time)

theorem CostTrace.live {s : Dynamic hs A hp point tag j} {ps d cs w primary} (r : CostTrace s ps d cs w primary) :
    s.outer.epoch.lines⊆ps.toFinset := by
  induction r with
  | start => exact Finset.empty_subset _
  | @add s ps d cs w c prior p big room fresh ticket ih =>
    change (s.outer.add p big room fresh).after.epoch.lines⊆_
    rw [(s.outer.add p big room fresh).geometry]
    intro a m; rcases Finset.mem_insert.mp m with rfl|hp
    · simp
    · simpa only [List.mem_toFinset] using List.mem_append_left [p] (List.mem_toFinset.mp (ih hp))
  | @erase s ps d cs w b prior i c lookup alive big mon ih =>
    change (s.outer.erase i c lookup alive big mon).after.epoch.lines⊆_
    rw [(s.outer.erase i c lookup alive big mon).geometry]; exact (Finset.erase_subset ..).trans ih

theorem CostTrace.volume {s : Dynamic hs A hp point tag j} {ps d cs w primary} (r : CostTrace s ps d cs w primary) :
    VolumeTrace s ps.length d (cs.map SecondaryCall.chunks).sum (cs.map (SecondaryCall.volume tag)).sum ∧
    (cs.map SecondaryCall.erased).sum=d := by
  induction r with
  | start base => exact ⟨.start base,rfl⟩
  | @add s ps d cs w c prior p big room fresh ticket ih =>
    let z := s.outer.add p big room fresh
    obtain ⟨k,v,e⟩ := z.data.measures tag
    change ((z.data.calls tag).map SecondaryCall.erased).sum=0 at e
    simp only [List.map_append,List.sum_append,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    exact ⟨by rw [k,v]; exact .add ih.1 p big room fresh ticket,by rw [ih.2,e,Nat.add_zero]⟩
  | @erase s ps d cs w b prior i c lookup alive big mon ih =>
    let z := s.outer.erase i c lookup alive big mon
    obtain ⟨k,v,e⟩ := z.data.measures tag
    simp only [List.map_append,List.sum_append]
    exact ⟨by rw [k,v]; exact .erase ih.1 i c lookup alive big mon,by rw [ih.2,e]⟩

end DCH.Parametric.Outer.Catalog.Dynamic
