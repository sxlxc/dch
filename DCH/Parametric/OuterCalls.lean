module

public import DCH.Parametric.RankPlacement

/-! A fixed-epoch public execution of the outer primary hierarchy. The
shadow kinetic state supplies a proof of allocator validity and the
potential. Physical operations use the projection consisting of blocks,
rank slots and owner addresses. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer

open Kinetic JoinDelete BlockState Tournament IntervalTree.Ledger Finset
open scoped Classical
abbrev Mutation := IntervalTree.Ledger.Change

structure Epoch {σ ops rep φ C H D} (hs : Merger.Spec (σ := σ) ops rep φ C) (A : Instance H D) (j : ℕ) where
  shadow : EpochState (Block rep) H A j 0
  count : ℕ
  valid : shadow.OK (primary hs) count
  capacity : count ≤ 2^(j+1)

def Epoch.start {σ ops rep φ C H D} (hs : Merger.Spec (σ := σ) ops rep φ C) (A : Instance H D) (j : ℕ) : Epoch hs A j :=
  ⟨EpochState.empty (primary hs) A j 0,0,(EpochState.empty_valid ..).1,Nat.zero_le _⟩

def Epoch.head {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    (s : Epoch hs A j) := Head.project s.shadow

def Epoch.lines {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    (s : Epoch hs A j) := s.shadow.layer.live (primary hs)

inductive Call {σ ops rep φ C H D} (hs : Merger.Spec (σ := σ) ops rep φ C) (A : Instance H D) (j : ℕ) :
    Epoch hs A j → List Mutation → List Point → ℕ → ℕ → Epoch hs A j → Prop
  | insert (s v : Epoch hs A j) (p : Point) (i : Address) (births : List (Birth rep)) (cs : List Mutation)
      (fresh : p ∉ s.lines) (run : (s.head.insert hs (degree j) p).ret = some ⟨v.head,i,births⟩)
      (geometry : v.lines = Insert.insert p s.lines) (placed : Laced births cs) :
      Call hs A j s (.singleton p::cs) [p] 0 (s.head.insert hs (degree j) p).time v
  | erase (s v : Epoch hs A j) (c : Cell (epochHeight j)) (i : Address)
      (cell : s.head.directory.cells i = some c) (live : c.live = true) (hit : Bool) (fresh : List Point)
      (run : (s.head.erase hs s.valid.2.2 i).ret = some ⟨v.head,c.slot,c.line,s.head.blocks.get c.slot,hit,fresh⟩)
      (geometry : v.lines = s.lines.erase c.line) (ranks : v.head.ranks = s.head.ranks)
      (fields : ∀ k, (v.head.blocks.get k).lines = if k=c.slot then (s.head.blocks.get c.slot).lines.erase c.line else (s.head.blocks.get k).lines) :
      Call hs A j s [.erase (s.head.blocks.get c.slot).lines c.line] [] 1 (s.head.erase hs s.valid.2.2 i).time v
  | place (s : Epoch hs A j) (held : Finset Point) (spans : Point → Set ℝ) :
      Call hs A j s [.place held spans] [] 0 0 s

theorem insert_total {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    (s : Epoch hs A j) (p : Point) (large : 256 ≤ j) (room : s.count+1 ≤ 2^(j+1)) (fresh : p ∉ s.lines) :
    ∃ (v : Epoch hs A j) (bs : List (Birth rep)), v.count = s.count+1 ∧
      (∀ cs, Laced bs cs → Call hs A j s (.singleton p::cs) [p] 0 (s.head.insert hs (degree j) p).time v) ∧
      (s.head.insert hs (degree j) p).time+outerCredit (primary hs) v.shadow ≤
        outerCredit (primary hs) s.shadow+3200*(A.factor+(primary hs).factor+1)*j := by
  obtain ⟨v,i,run,ok,lines,_,work⟩ := insert_budget hs s.shadow p s.count s.valid fresh large room
  let after : Epoch hs A j := ⟨v,s.count+1,ok,room⟩
  exact ⟨after,_,rfl,fun _ lace => .insert s after p i _ _ fresh run lines lace,work⟩

theorem erase_total {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    (s : Epoch hs A j) (i : Address) (c : Cell (epochHeight j)) (present : s.head.directory.cells i = some c)
    (alive : c.live = true) (large : 256 ≤ j) (mon : Monotone D) :
    ∃ v : Epoch hs A j, v.count = s.count ∧
      Call hs A j s [.erase (s.head.blocks.get c.slot).lines c.line] [] 1 (s.head.erase hs s.valid.2.2 i).time v ∧
      (s.head.erase hs s.valid.2.2 i).time+outerCredit (primary hs) v.shadow ≤ outerCredit (primary hs) s.shadow+
        500*(A.factor+(primary hs).factor+1)*(j+1)+A.factor*(D (2*blockCap j)+1) := by
  obtain ⟨v,hit,fresh,run,ok,lines,_,_,ranks,fields,pay⟩ := erase_budget hs s.shadow s.count s.valid mon i c present alive large s.capacity
  let after : Epoch hs A j := ⟨v,s.count,ok,s.capacity⟩
  exact ⟨after,rfl,.erase s after c i present alive hit fresh run lines ranks fields,pay⟩

theorem deleted_live {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    (s : Epoch hs A j) (c : Cell (epochHeight j)) (i : Address) (get : s.head.directory.cells i = some c)
    (live : c.live = true) : c.line ∈ s.lines := by
  have here := (s.valid.2.2.points c.slot c.line).2 ⟨i,c,get,rfl,live,rfl⟩
  have active : c.slot ∈ s.shadow.layer.ranks.flatten := by
    by_contra! no
    rw [s.valid.1.unused _ no,(primary hs).empty_set] at here; exact notMem_empty _ here
  exact (mem_blockUnion ..).2 ⟨_,by rw [flatten_rank]; exact List.mem_map_of_mem active,here⟩

theorem call_effect {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    {s v : Epoch hs A j} {cs ins d t} (step : Call hs A j s cs ins d t v) (w : Population)
    (r : Point → ℕ) (cal : Calibrated hs s.head r) (large : 256 ≤ j) :
    let xs := w.history cs
    LifeScheduled (rankBudget j) r xs ∧ Calibrated hs v.head (LastRanks r xs) ∧
      (∀ k old B H, (k,Update.promote old B H) ∈ xs → B ⊆ s.lines ∪ ins.toFinset) ∧
      v.lines ⊆ s.lines ∪ ins.toFinset ∧ v.lines.card+d = s.lines.card+ins.length := by
  cases step with
  | insert s p i bs cs fresh run geometry lace =>
    obtain ⟨sched,rk,inside⟩ := insertion_laced hs s.shadow p s.count s.valid fresh large s.capacity w r cal
      ⟨v.head,i,bs⟩ run cs lace
    exact ⟨sched,rk,by simpa [Epoch.lines] using inside,by simp [geometry],by simp [geometry,fresh]⟩
  | erase s c i cell live hit fresh run geometry ranks fields =>
    have subset (k) : (v.head.blocks.get k).lines ⊆ (s.head.blocks.get k).lines := by
      rw [fields]; split
      next e => subst k; exact erase_subset _ _
      next => rfl
    obtain ⟨sched,rk,inside⟩ := erase_effect hs s.head v.head c.line r _ w (rankBudget j) cal ranks geometry subset
    exact ⟨sched,rk,fun k old B H hm => (inside k old B H hm).elim,by simpa [geometry] using erase_subset c.line s.lines,
      by simpa [geometry] using card_erase_add_one (deleted_live s c i cell live)⟩
  | place held spans => exact ⟨trivial,cal,by simp [Population.history,Population.updates],by simp,by simp⟩

end DCH.Parametric.Outer
