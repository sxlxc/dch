module

public import DCH.Parametric.LiftReceipts
public import DCH.Parametric.SymbolicClock
import Mathlib.Tactic

/-! Replay a mixed physical primary history on genuinely lifted points.
For each raw history there is one finite set of old payload coordinates
whose specialization suffices for every intermediate and deletion
receipt. The alternative run uses ordinary real arithmetic throughout. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Lifted
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ→Merger.Inputs→Merger.LocatorTable→Prop}
  {φ : σ→ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D}
  {V : Type} {E : ℕ→ℕ} {hp : VerticalHeap V E} {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}
  {s : Dynamic hs A hp point tag j} {idx ps d sc cs w elapsed prim}

theorem SymbolicTrace.decode (r : SymbolicTrace s idx ps d sc cs w elapsed prim) :
    ∀ p∈ps,point (tag p)=p := by
  induction r with
  | start => simp
  | add _ p _ _ _ tk ih =>
    intro a m;rcases List.mem_append.mp m with old|last
    · exact ih a old
    · obtain rfl := List.mem_singleton.mp last;exact tk
  | erase _ _ _ _ _ _ _ ih => exact ih

theorem SymbolicTrace.replay (r : SymbolicTrace s idx ps d sc cs w elapsed prim)
    {S : Finset Point} (pool : ps.toFinset⊆S) :
    ∃ T : Finset Point, ∀ (f : Point≃Point) (η : ℝ), Coherent f S →
      (∀ p∈T,f p=Perturb.lift (Perturb.serialError tag) η p) →
      ∀ {U : Type} (hp' : VerticalHeap U E),
      ∃ (b : Dynamic hs A hp' (f ∘ point) (tag ∘ f.symm) j) (cost paid : ℕ),
        Frames f s.outer b.outer ∧ Dynamic.CostTrace b (ps.map f) d
          (sc.map (Sentinels.Symbolic.Call.real (Perturb.lift (Perturb.serialError tag) η) tag η)) cost paid := by
  induction r with
  | start base =>
    exact ⟨∅,fun f _ _ _ _ hp' => ⟨Dynamic.empty hs A hp' _ _ j base,0,0,empty_frames f base,.start base⟩⟩
  | @add s idx ps d sc cs w elapsed prim prior p big room fresh tk ih =>
    have prevPool : ps.toFinset⊆S := fun x m => pool (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp m)))
    have mem : p∈S := pool (by simp)
    obtain ⟨old,prev⟩ := ih prevPool
    let z := s.outer.add p big room fresh
    refine ⟨old∪addSupport z.data,?_⟩
    intro f η coh on U hp'
    obtain ⟨b,wb,pb,rel,history⟩ := prev f η coh (fun a ma => on a (Finset.mem_union_left _ ma)) hp'
    have enough : b.outer.epoch.count+1≤2^(j+1) := rel.count ▸ room
    have absent : f p∉b.outer.epoch.lines := rel.lines ▸ (by simpa only [f.injective.mem_finset_image] using fresh)
    have label : (f ∘ point) ((tag ∘ f.symm) (f p))=f p := by simp [tk]
    let z' := b.outer.add (f p) big enough absent
    obtain ⟨updated,receipt⟩ := rel.add S coh (prior.plain.live.trans prevPool) p mem big room fresh enough absent
    have same := add_real f tag tag η receipt (fun a ma => on a (Finset.mem_union_right _ ma))
    let done := b.insert (f p) big enough absent label
    refine ⟨done.ret,wb+done.time,pb+(b.outer.store.add hs (degree j) (rankBudget j) (f p)).time,updated,?_⟩
    simp only [List.map_append,List.map_singleton,same]
    exact .add history (f p) big enough absent label
  | @erase s idx ps d sc cs w elapsed prim prior i c loc alive big mon ih =>
    obtain ⟨old,prev⟩ := ih pool
    let z := s.outer.erase i c loc alive big mon
    refine ⟨old∪eraseSupport z.data,?_⟩
    intro f η coh on U hp'
    obtain ⟨b,wb,pb,rel,history⟩ := prev f η coh (fun a ma => on a (Finset.mem_union_left _ ma)) hp'
    obtain ⟨k,d',cell,alive',slot,p⟩ := rel.cell i c loc alive
    obtain ⟨updated,receipt⟩ := rel.erase S coh (prior.plain.live.trans pool) i c loc alive k d' cell alive' slot p big mon
    have same := erase_real f tag tag η receipt (fun a ma => on a (Finset.mem_union_right _ ma))
    refine ⟨(b.erase k d' cell alive' big mon).ret,wb+(b.erase k d' cell alive' big mon).time,
      pb+(b.outer.store.remove hs (rankBudget j) b.outer.epoch.valid.2.2 k).time,updated,?_⟩
    rw [List.map_append,same];exact .erase history k d' cell alive' big mon

end DCH.Parametric.Outer.Catalog
