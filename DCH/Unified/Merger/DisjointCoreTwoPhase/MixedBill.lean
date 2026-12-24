module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ExitBank
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Pairing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Engine Fusion Dispatch
open scoped Classical

variable {side : Bool}

open Phase

variable {s u v w : State} {f h g : Heap} {x : Word}
    {xs ys zs jobs kept start : List SiteData} {a b : Phase.Queue} {js : List Job}
    {r p t q i k : ℕ}

theorem Fusion.Mixed.origins_eq (rows : Mixed f h x xs jobs kept) :
    origins xs = origins jobs ∪ origins kept := by
  induction rows with
  | nil => simp [origins]
  | pass | join =>
    rename_i ih
    simp only [origins,ih]
    ac_rfl

theorem mixed_selection_bound
    (first : PhaseResult s u xs a r p i)
    (rows : Mixed f h x a.done jobs kept)
    (pack : jobs.reverse.Forall₂ Represents js) (built : Fused side v g js zs ys)
    (last : PhaseResult (candidates side v) w ys.reverse b t q k)
    (ends : ∀ j ∈ js, j.revLo.kind = .equality ∧ j.revHi.kind = .equality)
    (initial : origins xs ⊆ selectedSites start) :
    (newlySelected start (kept.reverse ++ zs.reverse) b.done).card ≤ a.picked + b.picked := by
  obtain ⟨e,m,front⟩ := first.marks
  obtain ⟨d,n,back⟩ := last.marks
  have carry := packed_names pack ends
  rw [origins_reverse,← built.cells.names_eq] at carry
  rw [origins_reverse] at back
  rw [rows.origins_eq] at front
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le e d).trans (Nat.add_le_add m n))
  intro pt mem
  obtain ⟨hit,fresh⟩ := Finset.mem_sdiff.mp mem
  have sub := selected_subset _ hit
  rw [origins_append,origins_append,origins_reverse,origins_reverse] at sub
  have one (h : pt ∈ origins jobs ∪ origins kept) : pt ∈ e ∪ d :=
    Finset.mem_union_left _ ((Finset.mem_union.mp (front h)).resolve_left (fun a => fresh (initial a)))
  rcases Finset.mem_union.mp sub with left | right
  · rcases Finset.mem_union.mp left with a|a
    · exact one (Finset.mem_union_right _ a)
    exact one (Finset.mem_union_left _ (carry (Finset.mem_union_left _ a)))
  rcases Finset.mem_union.mp (back right) with a|a
  · exact one (Finset.mem_union_left _ (carry (Finset.mem_union_right _ a)))
  exact Finset.mem_union_right _ a

theorem estimate_mixed (xs : List SiteData) (js : List Job) (a b : Phase.Queue) (m raw : ℕ) (n : ℕ) (boundN : n ≤ xs.length + a.picked) :
    effort xs js a b m raw + 110*n ≤ C_tp * units xs js a b m raw := by
  have pay := (fusion_bounds js).1
  have part (x d : ℕ) (le : x ≤ C_tp) := Nat.mul_le_mul_right d le
  have one := part (5*rate + 110) xs.length (by unfold C_tp;omega)
  have pack := part (5*rate + 110) js.length (by unfold C_tp;omega)
  rw [Nat.add_mul,Nat.mul_comm 5 rate,Nat.mul_assoc] at pack
  have two := part C_slice (a.tested+b.tested) (by unfold C_tp;omega)
  have three := part (pickPrice + 110) (a.picked+b.picked) (by unfold C_tp;omega)
  have four := part fusionPrice (volume js) (by unfold C_tp;omega)
  have six := part Cleanup.retired.rate m (by unfold C_tp;omega)
  have seven := part 16 raw (by unfold C_tp;omega)
  have bound : Cleanup.retired.rate + 65 ≤ C_tp := by unfold C_tp;omega
  rw [Nat.add_mul,Nat.mul_comm 5 rate,Nat.mul_assoc] at one
  rw [Nat.add_mul] at three
  simp only [effort,units,Cleanup.cost,Cleanup.reclaimCost,Cleanup.clock,Nat.mul_add,Nat.mul_one] at one two three ⊢
  omega

theorem mixed_bill {j : ℕ} (raw : ℕ)
    (first : PhaseResult s u xs a r p i)
    (rows : Mixed f h x a.done jobs kept)
    (pack : jobs.reverse.Forall₂ Represents js) (built : Fused side v g js zs ys)
    (fee : j + archiveReserve zs + archiveReserve ys + archiveReserve kept.reverse ≤
        archiveReserve a.done + 110*a.done.length + charges js + 13)
    (last : PhaseResult (candidates side v) w ys.reverse b t q k)
    (ends : ∀ z ∈ js, z.revLo.kind = .equality ∧ z.revHi.kind = .equality)
    (initial : origins xs ⊆ selectedSites start) :
    i+1+(j+1+(k+16+1+Cleanup.cost 0 raw)) +
      archiveReserve (kept.reverse ++ zs.reverse) + archiveReserve b.done +
      extra_core * (newlySelected start (kept.reverse ++ zs.reverse) b.done).card ≤
    archiveReserve xs + C_tp * units xs js a b 0 raw := by
  have marks := Nat.mul_le_mul_left extra_core (mixed_selection_bound first rows pack built last ends initial)
  have count := rows.reserve.2
  have len := pack.length_eq
  rw [List.length_reverse] at len
  have bill := last.bill
  rw [reverse_reserve,List.length_reverse,built.cells.length.2] at bill
  have hd := first.settled.2
  have cap := estimate_mixed xs js a b 0 raw kept.length (by omega)
  rw [effort,Nat.mul_add,Nat.mul_add,Nat.mul_add] at cap
  have := first.bill
  rw [show archiveReserve (kept.reverse ++ zs.reverse) =
    archiveReserve kept.reverse + archiveReserve zs by simp [archiveReserve]]
  rw [Nat.mul_add] at marks
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
