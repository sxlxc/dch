module

public import DCH.Parametric.CarryReport
public import DCH.Parametric.CoinHistory

/-! The ranks used in the witness account are derived from the actual
multiway carry. Each line advances precisely at the promotions involving
its block. Lines outside the carry keep their rank. -/

@[expose] public section
noncomputable section

namespace DCH.Parametric.Outer

open Kinetic BlockState JoinDelete Merger IntervalTree.Ledger Finset
open scoped Classical

def Ranked {σ rep} (r : Point → ℕ) (level : ℕ) : Buckets (Block (σ := σ) rep) → Prop
  | [] => True
  | b::bs => (∀ a ∈ b, ∀ p ∈ a.lines, r p = level) ∧ Ranked r (level+1) bs

theorem Ranked.congrOn {σ rep r s level} {bs : Buckets (Block (σ := σ) rep)}
    (ok : Ranked r level bs) (agree : ∀ a ∈ bs.flatten, ∀ p ∈ a.lines, s p = r p) :
    Ranked s level bs := by
  induction bs generalizing level with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨fun a ha p hp => (agree a (by simp [ha]) p hp).trans (ok.1 a ha p hp),
      ih ok.2 (fun a ha => agree a (by simp [ha]))⟩

theorem apartSets {K} (P : Primary K) (ks : List K) (separate : Apart P ks) :
    (↑(ks.map P.lines).toFinset : Set (Finset Point)).Pairwise Disjoint := by
  intro a ha b hb ne
  have memA : a ∈ ks.map P.lines := List.mem_toFinset.mp ha
  have memB : b ∈ ks.map P.lines := List.mem_toFinset.mp hb
  clear ha hb
  induction ks with
  | nil => simp at memA
  | cons k ks ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp separate
    rcases List.mem_cons.mp memA with e|e <;> rcases List.mem_cons.mp memB with f|f
    · exact (ne (e.trans f.symm)).elim
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp f; exact e ▸ head z hz
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp e; exact f ▸ (head z hz).symm
    · exact ih tail e f

def Birth.update {σ rep} (held : Finset Point) (z : Birth (σ := σ) rep) : ℕ × Update :=
  (z.rank,.promote (envelopeList z.moving) (z.moving.biUnion id) (hiddenByMerge z.moving held))

theorem births_history {σ rep} (w : Population) (steps : List (Birth (σ := σ) rep)) :
    w.history (steps.map Birth.change) = steps.map (Birth.update w.retained) := by
  induction steps generalizing w with
  | nil => rfl
  | cons z zs ih => simp [Population.history,Birth.change,Population.updates,ih,Population.after,Birth.update]

theorem journal_ranks {σ ops rep φ C} (hs : Spec (σ := σ) ops rep φ C) (held : Finset Point) (g h level : ℕ)
    (r : Point → ℕ) (x : Block rep) (bs : Buckets (Block rep))
    (apart : Apart (primary hs) (x::bs.flatten))
    (horizon : level+bs.length ≤ h) (head : ∀ p ∈ x.lines, r p = level) (valid : Ranked r level bs) :
    let P := primary hs
    let xs := (journal hs g level x bs).steps.map (Birth.update held)
    let ranks := LastRanks r xs
    LifeScheduled h r xs ∧ Ranked ranks level (carry P g x bs).buckets ∧
      ∀ p ∉ blockUnion P (x::bs.flatten), ranks p = r p := by
  let P := primary hs
  induction bs generalizing level x r with
  | nil =>
    exact ⟨trivial,⟨by simpa [journal,LastRanks] using head,trivial⟩,fun _ _ => rfl⟩
  | cons q qs ih =>
    by_cases stop : q.length+1 < g
    · simp only [journal,carry,stop,ite_true,List.map_nil,LastRanks]
      exact ⟨trivial,⟨fun a ha => (List.mem_cons.mp ha).elim (fun e => e ▸ head) (valid.1 a),valid.2⟩,fun _ _ => trivial⟩
    · let src := x::q
      let next := (group P src).ret
      let fresh : Birth rep := ⟨level+1,src,(streams src).ret,next,(envelopeStream next).ret⟩
      let u := (fresh.update held).2
      let data := blockUnion P src
      let ranks := u.lifeRanks r
      have allOK : Apart P (src++qs.flatten) := apart
      obtain ⟨srcOK,_,cross⟩ := List.pairwise_append.mp allOK
      have block : next.lines = data := group_union P src srcOK
      have same : fresh.moving.biUnion id = data := fresh.movingUnion.trans (selected_union hs src)
      have promoted (p : Point) : ranks p = r p + (if p ∈ data then 1 else 0) := by
        change r p+(if p ∈ fresh.moving.biUnion id then 1 else 0) = _
        rw [same]
      have headRank (p) (hp : p ∈ data) : r p = level := by
        obtain ⟨a,ha,m⟩ := (mem_blockUnion P src p).mp hp
        exact (List.mem_cons.mp ha).elim (fun e => head p (e ▸ m)) (fun t => valid.1 a t p m)
      have outside (a) (ha : a ∈ qs.flatten) (p) (hp : p ∈ a.lines) : p ∉ data := by
        intro hm
        obtain ⟨b,hb,hp'⟩ := (mem_blockUnion P src p).mp hm
        exact disjoint_left.mp (cross b hb a ha) hp' hp
      have enabled : u.valid r h (level+1) := by
        refine ⟨envelopeList_nodup _ ((apartSets P src srcOK).mono (Finset.erase_subset _ _)),fun _ => envelopeList_mem,?_⟩
        intro p hp; rw [same] at hp
        refine ⟨by rw [headRank _ hp],?_⟩
        simp only [List.length_cons] at horizon
        omega
      have ok := ih (level+1) ranks next (union_separate P src qs.flatten allOK)
        (by simpa [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm] using horizon)
        (fun p hp => by rw [block] at hp; simp [promoted,headRank p hp,hp])
        (valid.2.congrOn (fun a ha p hp => by simp [promoted,outside a ha p hp]))
      simp only [journal,carry,stop,ite_false,List.map_cons,LastRanks,LifeScheduled]
      refine ⟨⟨enabled,ok.1⟩,⟨by simp,ok.2.1⟩,?_⟩
      intro p hp
      have old : p ∉ data ∪ blockUnion P qs.flatten := by
        simpa only [data,src,blockUnion,List.flatten_cons,union_append,Finset.union_assoc] using hp
      have missed : p ∉ data := fun m => old (mem_union_left _ m)
      have out : p ∉ blockUnion P (next::qs.flatten) := by
        change p ∉ next.lines ∪ blockUnion P qs.flatten
        rwa [block]
      exact (ok.2.2 p out).trans (by simp [promoted,missed])

end DCH.Parametric.Outer
