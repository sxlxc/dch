module

public import DCH.Kinetic.Queue

/-! Forward expiration and scan counts over all block lifetimes of an epoch.
The sets below retain original insertion handles through block promotions. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Envelope

/-- A traversed complete activity interval in a historical deletion-only block. -/
structure Scan where
  block : Finset Point
  line : Point
  stored : line ∈ block
  start : ℝ
  finish : ℝ
  active : (activity block line).Nonempty
  traversed : activity block line ⊆ Set.Ioo start finish

theorem scan_count {ι : Type} [Fintype ι] [LinearOrder ι] (initial : Finset Point) (ev : ι → Scan)
    (first : ∀ i, (ev i).block ⊆ initial) (shrink : ∀ i j, i < j → (ev j).block ⊆ (ev i).block)
    (order : ∀ i j, i < j → (ev i).finish ≤ (ev j).start) : Fintype.card ι ≤ initial.card := by
  let f (i : ι) : initial := ⟨(ev i).line,first i (ev i).stored⟩
  have hlt {i j : ι} (h : i < j) : (ev i).line ≠ (ev j).line := by
    intro he
    apply scanned_at_most_once (shrink i j h) (order i j h) (ev i).active (ev i).traversed
    rw [he]; exact (ev j).traversed
  apply le_trans (Fintype.card_le_of_injective f ?_) (by simp)
  intro i j he
  have hline : (ev i).line = (ev j).line := congrArg Subtype.val he
  exact le_antisymm (le_of_not_gt (fun h => hlt h hline.symm)) (le_of_not_gt (fun h => hlt h hline))

/-- At a given rank, distinct promoted blocks use disjoint historical input
handles. Lines may occur at different ranks in different block lifetimes. -/
structure Lifetimes (S : Finset Point) (N : ℕ) (ι : Type) where
  initial : ι → Finset Point
  rank : ι → Fin N
  subset : ∀ i, initial i ⊆ S
  rank_disjoint : ∀ i j, rank i = rank j → i ≠ j → Disjoint (initial i) (initial j)

theorem Lifetimes.volume {S N ι} [Fintype ι] (G : Lifetimes S N ι) :
    ∑ i, (G.initial i).card ≤ S.card*N := by
  let put (a : Σ i, G.initial i) : S × Fin N := (⟨a.2.val,G.subset a.1 a.2.property⟩,G.rank a.1)
  have hi : Function.Injective put := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hval : a.val = b.val := congrArg (fun p => p.1.val) he
    have hr : G.rank i = G.rank j := congrArg Prod.snd he
    have hij : i = j := by
      by_contra! hne
      exact Finset.disjoint_left.mp (G.rank_disjoint i j hr hne) a.property (hval ▸ b.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hval)
  simpa [Fintype.card_sigma] using Fintype.card_le_of_injective put hi

/-- Histories of scans and of fresh answers returned after forward-time scans.
An external deletion can produce an additional answer and is charged once. -/
structure LifetimeTrace (B : Finset Point) where
  advances : ℕ
  advance : Fin advances → Change
  adv_first : ∀ i, (advance i).block ⊆ B
  adv_shrink : ∀ i j, i < j → (advance j).block ⊆ (advance i).block
  adv_order : ∀ i j, i < j → (advance i).finish ≤ (advance j).start
  scans : ℕ
  scan : Fin scans → Scan
  scan_first : ∀ i, (scan i).block ⊆ B
  scan_shrink : ∀ i j, i < j → (scan j).block ⊆ (scan i).block
  scan_order : ∀ i j, i < j → (scan i).finish ≤ (scan j).start

/-- Total queue registration, lazy-secondary maintenance, and complete scans
inside block lifetimes. Here every promotion level has disjoint blocks;
the rank count and degree cost are taken from the logarithmic method. -/
theorem forward_event_bound {S j n ι} [Fintype ι] (hj : 256 ≤ j) (hn : n ≤ 2^(j+1))
    (G : Lifetimes S (Blocks.schedule (degree j) n).length ι)
    (T : ∀ i, LifetimeTrace (G.initial i)) (queries externalDeletes : ℕ) :
    queries + (∑ i, (T i).scans) + ((∑ i, (T i).advances) + externalDeletes)*(degreeLog j+1) ≤
    queries + 8*S.card*j + externalDeletes*(degreeLog j+1) := by
  have ha (i : ι) : (T i).advances ≤ (G.initial i).card := by
    simpa using change_count _ _ (T i).adv_first (T i).adv_shrink (T i).adv_order
  have hs (i : ι) : (T i).scans ≤ (G.initial i).card := by
    simpa using scan_count _ _ (T i).scan_first (T i).scan_shrink (T i).scan_order
  have ha' := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)).trans G.volume
  have hs' := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)).trans G.volume
  have hcost := (epoch_blocks hj hn).2.1
  have hcap := Nat.mul_le_mul_left S.card hcost
  have hprod := Nat.mul_le_mul_right (degreeLog j+1) ha'
  have hpeak : (Blocks.schedule (degree j) n).length ≤ 4*j :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hcost
  nlinarith [Nat.mul_le_mul_left S.card hpeak]

end DCH.Kinetic

namespace DCH.Kinetic

/-- The actual handles expired by every forward call. Within a deletion-only
lifetime, summing popped queue records is bounded by its number of input
lines; the remaining prefix checks take exactly one comparison per call. -/
theorem queue_trace_bound {ι : Type} [Fintype ι] {N : ℕ} (initial : ι → Finset Point)
    (B : Fin N → ι → Finset Point) (start finish : Fin N → ℝ)
    (Q : ∀ j, Queue (B j) (start j)) (forward : ∀ j, start j ≤ finish j)
    (get : ∀ j i, RightAnswer (B j i) (finish j))
    (first : ∀ j i, B j i ⊆ initial i)
    (shrink : ∀ j k, j < k → ∀ i, B k i ⊆ B j i)
    (order : ∀ j k, j < k → finish j ≤ start k) :
    (∑ j, (popUntil (finish j) (Q j).entries).blocks.length) ≤ ∑ i, (initial i).card ∧
    (∑ j, (popUntil (finish j) (Q j).entries).comparisons) ≤ N + ∑ i, (initial i).card := by
  classical
  let ev (j : Fin N) := (popUntil (finish j) (Q j).entries).blocks
  let E := Σ j : Fin N, (ev j).toFinset
  let out (j : Fin N) (i : ι) := (Q j).advance (finish j) (forward j) (get j) i
  let f (a : E) : Σ i : ι, initial i :=
    ⟨a.2.val,⟨(out a.1 a.2.val).line,first _ _ (out _ _).stored⟩⟩
  have distinct (i : ι) (j k : Fin N) (hlt : j < k) (hk : i ∈ ev k) :
      (out j i).line ≠ (out k i).line := by
    have hn := ((Q k).advance_changed (finish k) (forward k) (get k) i).2 hk
    exact changed_ne_previous (shrink _ _ hlt i) (order _ _ hlt) (forward k) (out j i).rightActive
      ((Q k).answers i).rightActive (out k i).rightActive ((Q k).answers i).stored (out k i).stored hn.symm
  have inj : Function.Injective f := by
    rintro ⟨j,⟨i,hi⟩⟩ ⟨k,⟨b,hb⟩⟩ he
    have hkey : i = b := congrArg Sigma.fst he
    subst b
    have hl : (out j i).line = (out k i).line := congrArg (fun p : Σ b, initial b => p.2.val) he
    have hjk : j = k := le_antisymm
      (le_of_not_gt (fun hh => distinct i k j hh (List.mem_toFinset.mp hi) hl.symm))
      (le_of_not_gt (fun hh => distinct i j k hh (List.mem_toFinset.mp hb) hl))
    subst k; rfl
  have hcard := Fintype.card_le_of_injective f inj
  simp only [E,Fintype.card_sigma,Fintype.card_coe] at hcard
  have he (j : Fin N) : (ev j).toFinset.card = (ev j).length :=
    List.toFinset_card_of_nodup ((Q j).popped _).2.1
  simp_rw [he] at hcard
  dsimp only [ev] at hcard
  refine ⟨hcard,?_⟩
  simp_rw [fun j => ((Q j).popped (finish j)).1]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

end DCH.Kinetic
