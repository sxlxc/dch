module

public import DCH.Parametric.ReachableQuery
public import DCH.IntervalTree.MutableSpace

/-! Retained space for both sides of a mutable epoch. A catalog counts
its 2–3 tree records and the lists of vertices in its chunks; cached
extreme leaves are references. The primary handle and block caches are
counted over all slots, including free ones. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

def treeWords (t : Tree) := let cs := sequence t
  (match t with | none => 0 | some root => 3*records root.tree)+3*cs.length+(cs.flatMap Piece.points).length

theorem tree_words {σ rep h} (s : Tree) (b : Block (σ:=σ) rep) (ok : Represents s b.lines h) :
    treeWords s ≤ 10*b.weight := by
  have num := catalog_fit ok
  have flat : (sequence s).flatMap Piece.points=UpperChain b.lines := ok.1
  have lines := (chain_size b.lines).trans b.fit
  cases s with
  | none => exact Nat.zero_le _
  | some root =>
    have bound := (size_bounds root.tree).2
    change (sequence (some root)).length ≤ _ at num
    change 3*records root.tree+3*(sequence (some root)).length+((sequence (some root)).flatMap Piece.points).length ≤ _
    rw [flat]
    change records root.tree+1 ≤ 2*(sequence (some root)).length at bound
    omega

variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

def Frame.words (f : Frame hs A j) :=
  let s := f.epoch.shadow
  let slots := epochSlots s
  let h := epochHeight j
  (slots.map (fun i => (BlockState.primary hs).space (f.epoch.head.blocks.get i))).sum +
    (slots.map (fun i => treeWords (f.chunks.get i))).sum + slots.length*(h+6)+s.layer.ranks.length+2*(handleList s).length+2

theorem Frame.words_bound (f : Frame hs A j) (big : 256≤j) :
    f.words ≤ 3000*(A.factor+(BlockState.primary hs).factor+1)*(f.epoch.count+2^j+1) := by
  let s := f.epoch.shadow
  let slots := epochSlots s
  let P := BlockState.primary hs
  have old := epoch_storage_bound P s f.epoch.valid big
  have total := total_slot_weight P s f.epoch.valid
  have num : slots.length = 2^epochHeight j := by simpa [slots,epochSlots] using allocated_epoch P s.layer f.epoch.valid.1
  have table := (epoch_storage big).2
  have rows : (slots.map (fun i => treeWords (f.chunks.get i))).sum ≤ 10*f.epoch.count := by
    rw [←total]
    have weighed := List.sum_le_sum (l:=slots) (f:=fun i => treeWords (f.chunks.get i))
      (g:=fun i => 10*P.weight (s.layer.blocks.get i))
      (fun i _ => tree_words (f.chunks.get i) (s.layer.blocks.get i) (f.valid i))
    simpa only [List.sum_map_mul_left] using weighed
  change (slots.map (fun r => P.space (s.layer.blocks.get r))).sum + _+slots.length*(epochHeight j+6)+s.layer.ranks.length+2*(handleList s).length+2 ≤ _
  change (slots.map (fun r => P.space (s.layer.blocks.get r))).sum + _+_+_+_+slots.length*(epochHeight j+2)+
    s.layer.ranks.length+2*(handleList s).length+1 ≤ 2000*(A.factor+P.factor+1)*(f.epoch.count+2^j+1) at old
  have lim : slots.length ≤ 96*2^j := num ▸ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans table
  simp only [Nat.mul_add,Nat.mul_one] at old ⊢
  nlinarith only [rows,old,lim,Nat.zero_le (A.factor*f.epoch.count),Nat.zero_le (P.factor*f.epoch.count),
    Nat.zero_le (A.factor*2^j),Nat.zero_le (P.factor*2^j)]

def Dynamic.words (s : Dynamic hs A hp point tag j) := s.outer.words+mutableWords hp s.index s.outer.epoch.count

theorem Dynamic.Reach.space {s : Dynamic hs A hp point tag j} {n d k} (reach : Dynamic.Reach s n d k) (big : 256≤j) :
    s.words ≤ 20000*(hp.factor+A.factor+(BlockState.primary hs).factor+1)*(n+2^j+1) := by
  obtain ⟨count,cards,_,_⟩ := reach.counts
  have cap := (reach.capacity big).2
  have primaryWork := s.outer.words_bound big
  have bound := stage_space (Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1) hp point s.index s.staged n
    (Finset.card_image_le.trans (show s.outer.epoch.lines.card≤n by omega))
  change mutableWords hp s.index n ≤ (2*hp.factor+50)*(n+2*keySize s.index+1) at bound
  rw [pow_add,show (2:ℕ)^6=64 by decide] at cap
  change s.outer.words+mutableWords hp s.index s.outer.epoch.count ≤ _
  rw [count] at primaryWork ⊢
  have prod := Nat.mul_le_mul_left (2*hp.factor+50) (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 cap) n) 1)
  nlinarith only [primaryWork,bound,prod,Nat.zero_le (hp.factor*n),Nat.zero_le (A.factor*2^j),Nat.zero_le ((BlockState.primary hs).factor*2^j)]

end DCH.Parametric.Outer.Catalog
