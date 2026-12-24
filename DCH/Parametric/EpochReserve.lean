module

public import DCH.Parametric.MixedEpoch

/-! Turn the cumulative fixed-epoch bound into a one-step potential.
The balance is a proof quantity: neither the history nor the counter
of actual elapsed operations is stored in the search structure. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Dynamic
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

abbrev OptimalPrimary (hs : Merger.Spec ops rep φ C) := historicalKineticHeap (BlockState.primary hs)
abbrev Local (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ) :=
  Dynamic hs (OptimalPrimary hs) hp point tag j

def Allowance (U : Set Point) (s : Local hs hp point tag j) (z : ℕ) := ∃ ps d cs t prim,
  CostTrace s ps d cs t prim ∧ (↑ps.toFinset : Set Point)⊆U ∧
    t+z=fixedFactor hs hp*((ps.length+2^j)*j+d*(E (j^4))^2)

def Funded (U : Set Point) (s : Local hs hp point tag j) := ∃ z,Allowance U s z

def reserve (U : Set Point) (s : Local hs hp point tag j) := if has : Funded U s then Nat.find has else 0

theorem least {U} {s : Local hs hp point tag j} {a : ℕ} (w : Allowance U s a) : reserve U s≤a := by
  have has : Funded U s := ⟨_,w⟩
  simp only [reserve,dite_eq_left has];exact Nat.find_min' has w

theorem funded_min {U} {s : Local hs hp point tag j} (w : Funded U s) : Allowance U s (reserve U s) := by
  simp only [reserve,dite_eq_left w];exact Nat.find_spec w

theorem priced_path {U} {s : Local hs hp point tag j} {ps d cs t prim} (tr : CostTrace s ps d cs t prim)
    (inside : (↑ps.toFinset : Set Point)⊆U) (gen : PairSeparated U) (big : 256≤j) (mon : Monotone E) :
    ∃ z, Allowance U s z ∧ t+z=fixedFactor hs hp*((ps.length+2^j)*j+d*(E (j^4))^2) := by
  let money := fixedFactor hs hp*((ps.length+2^j)*j+d*(E (j^4))^2)
  have price : t≤money := tr.fixed_epoch (fun l hl r hr lr u hu v hv uv => gen l (inside hl) r (inside hr) lr u (inside hu) v (inside hv) uv) big mon
  exact ⟨money-t,⟨ps,d,cs,t,prim,tr,inside,Nat.add_sub_of_le price⟩,Nat.add_sub_of_le price⟩

theorem reserve_start (U : Set Point) (j base : ℕ) :
    let s := Dynamic.empty hs (OptimalPrimary hs) hp point tag j base
    Funded U s ∧ reserve U s≤fixedFactor hs hp*2^j*j := by
  have w : Allowance U (Dynamic.empty hs (OptimalPrimary hs) hp point tag j base) (fixedFactor hs hp*2^j*j) :=
    ⟨[],0,[],0,0,.start _,by simp,by simp [Nat.mul_assoc]⟩
  exact ⟨⟨_,w⟩,least w⟩

theorem reserve_insert {U} (gen : PairSeparated U) (mon : Monotone E) (s : Local hs hp point tag j)
    (funded : Funded U s) (p : Point) (big room fresh ticket) (inside : p∈U) :
    let z := s.insert p big room fresh ticket
    Funded U z.ret ∧ z.time+reserve U z.ret≤reserve U s+fixedFactor hs hp*j := by
  obtain ⟨ps,d,cs,t,prim,tr,valid,money⟩ := funded_min funded
  have scope : (↑(ps++[p]).toFinset : Set Point)⊆U := by
    intro x m;rcases List.mem_append.mp (List.mem_toFinset.mp m) with prior|new_
    · exact valid (List.mem_toFinset.mpr prior)
    · exact List.mem_singleton.mp new_ ▸ inside
  obtain ⟨a,allow,total⟩ := priced_path (.add tr p big room fresh ticket) scope gen big mon
  have paid := least allow
  simp only [List.length_append,List.length_singleton] at total
  refine ⟨⟨_,allow⟩,?_⟩
  nlinarith only [total,money,paid]

theorem reserve_erase {U} (gen : PairSeparated U) (mon : Monotone E) (s : Local hs hp point tag j)
    (funded : Funded U s) (i : Address) (c : Cell (epochHeight j)) (lookup alive big) :
    let z := s.erase i c lookup alive big Rebuild.logBudget_mono
    Funded U z.ret ∧ z.time+reserve U z.ret≤reserve U s+fixedFactor hs hp*(E (j^4))^2 := by
  obtain ⟨ps,d,cs,t,prim,tr,valid,money⟩ := funded_min funded
  obtain ⟨a,allow,total⟩ := priced_path (.erase tr i c lookup alive big Rebuild.logBudget_mono) valid gen big mon
  have paid := least allow
  refine ⟨⟨_,allow⟩,?_⟩
  nlinarith only [total,money,paid]

end DCH.Parametric.Outer.Catalog.Dynamic
