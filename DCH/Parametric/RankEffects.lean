module

public import DCH.Parametric.HeadErase

/-! Rank-state effects of a complete outer insertion or deletion.
New lifetimes start at zero. No geometric rank hypothesis is imposed
on an operation's caller. -/

@[expose] public section
noncomputable section

namespace DCH.Parametric.Outer

open Kinetic BlockState JoinDelete Merger Tournament IntervalTree.Ledger Finset
open scoped Classical

def Head.data {σ rep h} (s : Head (σ := σ) rep h) := rankData s.blocks.get s.ranks

def Head.live {σ ops rep φ C h} (hs : Merger.Spec (σ := σ) ops rep φ C) (s : Head rep h) := blockUnion (primary hs) s.data.flatten

def Calibrated {σ ops rep φ C h} (hs : Merger.Spec (σ := σ) ops rep φ C) (s : Head rep h) (r : Point → ℕ) :=
  Ranked r 0 s.data ∧ ∀ p ∉ s.live hs, r p = 0

theorem journal_inside {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (g level : ℕ) (x : Block rep)
    (bs : Buckets (Block rep)) (apart : Apart (primary hs) (x::bs.flatten)) (held : Finset Point) :
    ∀ k old B H, (k,Update.promote old B H) ∈ (journal hs g level x bs).steps.map (Birth.update held) →
      B ⊆ blockUnion (primary hs) (x::bs.flatten) := by
  let P := primary hs
  induction bs generalizing level x with
  | nil => simp [journal]
  | cons q qs ih =>
    by_cases done : q.length+1 < g
    · simp [journal,done]
    · let src := x::q
      let next := (group P src).ret
      let birth : Birth rep := ⟨level+1,src,(streams src).ret,next,(envelopeStream next).ret⟩
      have allOK : Apart P (src++qs.flatten) := apart
      have first := (List.pairwise_append.mp allOK).1
      have total : blockUnion P (x::(q::qs).flatten) = blockUnion P src ∪ blockUnion P qs.flatten :=
        union_append P src qs.flatten
      have after : blockUnion P (next::qs.flatten) = blockUnion P (x::(q::qs).flatten) := by
        change P.lines next ∪ _ = _; rw [group_union P src first,total]
      intro k old B H hm
      simp only [journal,done,ite_false,List.map_cons,List.mem_cons] at hm
      rcases hm with me|rest
      · have e : (k,Update.promote old B H) = birth.update held := me
        have eq : B = birth.moving.biUnion id := (Update.promote.inj (congrArg Prod.snd e)).2.1
        rw [eq,birth.movingUnion,show birth.selected.biUnion id = blockUnion P src from selected_union hs src,total]
        exact subset_union_left
      · exact after ▸ ih (level+1) next (union_separate P src qs.flatten allOK) k old B H rest

theorem epoch_rank_cap {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t)
    (n : ℕ) (ok : s.OK P n) (large : 256 ≤ j) (cap : n ≤ 2^(j+1)) : s.layer.ranks.length ≤ rankBudget j := by
  let g := degree j
  have two : 2 ≤ g := Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales large).1
  have len := (Blocks.rank_bound two n).1
  rw [←ok.2.1.1,List.length_map] at len
  have small : Nat.log g n ≤ (j+1)/degreeLog j := by
    simpa [g,degree,Nat.log_pow (by decide : 1<2)] using Nat.log_mono_right (b := g) cap
  exact len.trans (Nat.add_le_add_left small 1)

theorem insert_effect {σ ops rep φ C H D j t} (hs : Spec (σ := σ) ops rep φ C) {A : Instance H D}
    (s : EpochState (Block rep) H A j t) (a : Point) (n : ℕ) (ok : s.OK (primary hs) n)
    (fresh : a ∉ s.layer.live (primary hs)) (large : 256 ≤ j) (cap : n ≤ 2^(j+1))
    (w : Population) (r : Point → ℕ) (cal : Calibrated hs (Head.project s) r)
    (z : Insertion rep (epochHeight j)) (run : ((Head.project s).insert hs (degree j) a).ret = some z) :
    let cs := Change.singleton a::z.births.map Birth.change
    let xs := w.history cs
    LifeScheduled (rankBudget j) r xs ∧ Calibrated hs z.head (LastRanks r xs) ∧
      ∀ k old B H, (k,Update.promote old B H) ∈ xs → B ⊆ insert a (s.layer.live (primary hs)) := by
  let P := primary hs
  let bs := (Head.project s).data
  let seed := (P.singleton a).ret
  let g := degree j
  let held := insert a w.retained
  have leaf : seed.lines = {a} := P.leaf_set a
  have before : Apart P (seed::bs.flatten) := by
    refine List.pairwise_cons.mpr ⟨?_,ok.1.apart⟩
    intro b hb
    change Disjoint seed.lines b.lines; rw [leaf,disjoint_singleton_left]
    exact fun m => fresh ((mem_blockUnion ..).2 ⟨b,hb,m⟩)
  have out := (physical_insert_sim hs s a n ok fresh).1
  rw [run] at out
  cases ghost : (s.insert (primary hs) a).ret with
  | none => simp [ghost] at out
  | some v =>
    rw [ghost] at out
    obtain ⟨v,i⟩ := v
    have births := congrArg Insertion.births (Option.some.inj out)
    let events := (journal hs g 0 seed bs).steps.map (Birth.update held)
    have hist : w.history (.singleton a::z.births.map Birth.change) = events := by
      simp only [Population.history,Population.updates,List.nil_append,births,births_history]; rfl
    have live : blockUnion P (seed::bs.flatten) = insert a (s.layer.live P) := by
      change seed.lines ∪ _ = _; rw [leaf,singleton_union]; rfl
    obtain ⟨sched,rk,outer⟩ := journal_ranks hs held g (rankBudget j) 0 r seed bs before
      (by simpa [bs,Head.data,rankData,Head.project] using epoch_rank_cap P s n ok large cap)
      (fun p m => (mem_singleton.mp (leaf ▸ m)) ▸ cal.2 a fresh) cal.1
    have shape := insert_geometry hs (Head.project s) g a z ok.1.distinct run
    have newLive : z.head.live hs = blockUnion P (seed::bs.flatten) := by
      unfold Head.live Head.data
      rw [shape]
      exact (carry_live P g seed bs before).1
    dsimp only
    rw [hist]
    refine ⟨sched,⟨by unfold Head.data; rw [shape]; exact rk,?_⟩,?_⟩
    · intro p hp
      rw [newLive] at hp
      exact (outer p hp).trans (cal.2 p (fun m => hp (mem_union_right _ m)))
    · intro k old B H hh
      rw [←live]; exact journal_inside hs g 0 seed bs before held k old B H hh

theorem forces_effect (h : ℕ) (r : Point → ℕ) (xs : List Point) :
    LifeScheduled h r (xs.map (fun p => (0,Update.force p))) ∧
    LastRanks r (xs.map (fun p => (0,Update.force p))) = r ∧
    ∀ k old B H, (k,Update.promote old B H) ∉ xs.map (fun p => (0,Update.force p)) := by
  induction xs with
  | nil => exact ⟨trivial,rfl,by simp⟩
  | cons p xs ih => exact ⟨⟨trivial,ih.1⟩,ih.2.1,by simp⟩

theorem ranked_sub {σ rep h} {old new_ : Cache (Block (σ := σ) rep) h} {ids : Buckets (Route h)}
    {rr : Point → ℕ} (p : Point) (level : ℕ) (ranked : Ranked rr level (rankData old.get ids))
    (sub : ∀ j, (new_.get j).lines ⊆ (old.get j).lines)
    (missing : ∀ j ∈ ids.flatten, p ∉ (new_.get j).lines) :
    Ranked (Function.update rr p 0) level (rankData new_.get ids) := by
  induction ids generalizing level with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨?_,ih _ ranked.2 (fun j m => missing j (by simp [m]))⟩
    rintro k hk q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    have ne : q ≠ p := fun e => missing j (by simp [hj]) (e ▸ hq)
    exact (Function.update_of_ne ne ..).trans (ranked.1 _ (List.mem_map_of_mem hj) _ (sub _ hq))

theorem erase_effect {σ ops rep φ C h} (hs : Spec (σ := σ) ops rep φ C) (s v : Head rep h)
    (p : Point) (r : Point → ℕ) (B : Finset Point) (w : Population) (height : ℕ)
    (cal : Calibrated hs s r) (ranks : v.ranks = s.ranks) (live : v.live hs = (s.live hs).erase p)
    (sub : ∀ i, (v.blocks.get i).lines ⊆ (s.blocks.get i).lines) :
    let xs := w.history [.erase B p]
    LifeScheduled height r xs ∧ Calibrated hs v (LastRanks r xs) ∧
      ∀ k old U H, (k,Update.promote old U H) ∉ xs := by
  let rr := Function.update r p 0
  let ps := resurfacingMoves B w.retained p w.span
  have hist : w.history [.erase B p] = (0,Update.remove p)::ps.map (fun a => (0,Update.force a)) := by
    simp [Population.history,Population.updates,ps]
  obtain ⟨sched,last,no⟩ := forces_effect height rr ps
  rw [hist]
  refine ⟨⟨trivial,sched⟩,?_,?_⟩
  · change Calibrated hs v (LastRanks rr (ps.map _))
    rw [last]
    refine ⟨?_,?_⟩
    · unfold Head.data; rw [ranks]; apply ranked_sub p _ cal.1 sub
      intro j hj mem
      have m : p ∈ v.live hs := (mem_blockUnion ..).2 ⟨_,by rw [Head.data,flatten_rank,ranks]; exact List.mem_map_of_mem hj,mem⟩
      simp [live] at m
    · intro q outside
      by_cases e : q=p
      · simp [rr,e]
      · simp only [rr,Function.update_of_ne e]
        exact cal.2 _ (fun m => outside (live ▸ mem_erase.mpr ⟨e,m⟩))
  · simp

end DCH.Parametric.Outer
