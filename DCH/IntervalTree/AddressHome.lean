module

public import DCH.IntervalTree.AddressSpans
import Mathlib.Tactic

/-! Return a stable physical address and its closed key span for a
chunk home. The same page comparisons used by endpoint insertion are
used to select this location. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree
open Cslib.Algorithms.Lean Set

theorem Directory.map_shared {α β} (f : α → β) (a b : ℝ) (d : Directory α) :
    (d.map f).shared a b = ⟨(d.shared a b).ret.map (Child.map f),(d.shared a b).time⟩ := by
  induction d with
  | tip => rfl
  | fork lo hi k l r il ir =>
    by_cases c : b<k <;> by_cases e : k<a <;> simp [Directory.map,Directory.shared,c,e,il,ir]

namespace Addressed

def Site.name (z : Site) : NodeName := (z.height,z.lo)
def Site.erase (z : Site) : Cached.Home := ⟨z.name,z.lo,z.hi⟩

def locate (a b : ℝ) : (h : ℕ) → Tree h → TimeM ℕ Site
  | 0,t => ⟨self 0 t,1⟩
  | h+1,t =>
    let z := t.2.dir.shared a b
    match z.ret with
    | none => ⟨self (h+1) t,z.time+1⟩
    | some c => let u := locate a b h c.data; ⟨u.ret,z.time+u.time+1⟩

theorem self_forget (h : ℕ) (t : Tree h) : (self h t).erase = Cached.self h (forget h t) := by
  cases h <;> simp [self,Site.erase,Site.name,entry,forget,Cached.entry,Cached.self,Store.map]

theorem locate_sim (a b : ℝ) (h : ℕ) (t : Tree h) :
    Cached.locate a b h (forget h t) = ⟨(locate a b h t).ret.erase,(locate a b h t).time⟩ := by
  induction h with
  | zero => exact congrArg (fun r => (⟨r,1⟩ : TimeM ℕ _)) (self_forget 0 t).symm
  | succ h ih =>
    have aligned := Directory.map_shared (forget h) a b t.2.dir
    have same : (forget (h+1) t).dir.shared a b = _ := aligned
    rw [Cached.locate,same,locate]
    cases sel : (t.2.dir.shared a b).ret with
    | none => simp [self_forget]
    | some c => simp [Child.map,ih]

def keys (h : ℕ) (t : Tree h) := Cached.keys h (forget h t)

theorem keys_succ (h : ℕ) (t : Tree (h+1)) : keys (h+1) t = t.2.entries.flatMap (fun c => keys h c.data) := by
  change ((t.2.map (forget h)).entries.flatMap (fun c => Cached.keys h c.data)) = _
  simp [keys,List.flatMap_map,Child.map]

theorem shared_mem {α} (p : Directory α) (a b : ℝ) {c : Child α} (hit : (p.shared a b).ret = some c) : c ∈ p.page.entries := by
  induction p with
  | tip e => exact (Option.some.inj hit) ▸ List.mem_singleton_self _
  | fork _ _ k l r il ir =>
    by_cases left : b<k
    · exact List.mem_append_left _ (il (by simpa [Directory.shared,left] using hit))
    · by_cases right : k<a
      · exact List.mem_append_right _ (ir (by simpa [Directory.shared,left,right] using hit))
      · simp [Directory.shared,left,right] at hit

theorem locate_present (a b : ℝ) (h : ℕ) (t : Tree h) : (locate a b h t).ret ∈ sites h t := by
  induction h with
  | zero => exact List.mem_cons_self
  | succ h ih =>
    cases hit : (t.2.dir.shared a b).ret with
    | none => simp [locate,hit,sites]
    | some c =>
      simp only [locate,hit]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,shared_mem _ _ _ hit,ih _⟩)

theorem locate_ok {g min h : ℕ} (t : Tree h) (vt : Valid g min h t) (a b : ℝ) (ord : a ≤ b)
    (aStored : a ∈ keys h t) (bStored : b ∈ keys h t) :
    let out := locate a b h t
    let I : Range := ⟨a,b,EReal.coe_le_coe_iff.mpr ord⟩
    ((Cached.route h (forget h t)).layout.canonical I).ret = some out.ret.name ∧
      Icc a b ⊆ out.ret.span ∧ out.time ≤ (h+1)*(2*Nat.clog 2 (2*g)+2) := by
  have h := Cached.locate_correct _ vt a b ord aStored bStored
  dsimp only at h
  rw [locate_sim] at h
  exact ⟨h.1,Icc_subset_Icc h.2.1 h.2.2.1,h.2.2.2⟩

end Addressed
end DCH.IntervalTree.BTree
