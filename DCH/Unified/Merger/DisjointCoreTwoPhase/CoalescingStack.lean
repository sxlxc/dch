module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.BatchFrame
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusedBands
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

variable {S T : Finset Point} {H D : Finset Shortcut}
    {tab : CandidateTable T} {blocks : List (HeldSegment S D tab)}

inductive CoalescingStack (mode : BandJob → HeldSegment S D tab → Prop) (f : Heap)
    (rel : SiteBand S T H → SiteData → Prop) :
    Heap → Word → List (SiteBand S T H) → List SiteData → List (HeldSegment S D tab) → Prop
  | nil : CoalescingStack mode f rel f .nil [] [] []
  | ordinary {h w bs zs blocks a b p z}
      (tail : CoalescingStack mode f rel h w bs zs blocks) (cell : Payload f z)
      (model : rel (.ordinary (.normal a b)) z) (fresh : z.addr ∉ h) :
      CoalescingStack mode f rel (h.insert z.addr (siteRow z p w)) (.ptr z.addr)
        (.ordinary (.normal a b) :: bs) (z::zs) blocks
  | skip {g v h w raw bs zs blocks}
      (tail : CoalescingStack mode f rel h w bs zs blocks)
      (rows : ReverseBatch g v raw h w none) :
      CoalescingStack mode f rel g v (raw ++ bs) zs blocks
  | pair {g v h w raw bs zs blocks j block e r}
      (tail : CoalescingStack mode f rel h w bs zs blocks)
      (rows : ReverseBatch g v raw h w (some (e,r,j)))
      (ready : mode j block) (ends : Seeding.columns block = (e.point.1,r.point.1)) :
      CoalescingStack mode f rel g v (raw ++ bs) zs (block::blocks)

variable {mode : BandJob → HeldSegment S D tab → Prop} {f h : Heap}
    {rel : SiteBand S T H → SiteData → Prop} {w : Word}
    {bs : List (SiteBand S T H)} {zs : List SiteData}

theorem CoalescingStack.contains (a : CoalescingStack mode f rel h w bs zs blocks) :
    Seed.Contains f h := by
  induction a with
  | nil => exact fun _ _ lk => lk
  | ordinary _ _ _ fresh ih => exact fun _ _ lk => Divide.include_insert fresh _ _ _ (ih _ _ lk)
  | skip _ rows ih | pair _ rows _ _ ih => exact fun _ _ lk => rows.bounds.1 _ _ (ih _ _ lk)

theorem CoalescingStack.insert (a : CoalescingStack mode f rel h w bs zs blocks) {i : ℕ}
    (fresh : i ∉ h) (r : TieBookWrapper.Row) :
    CoalescingStack mode (f.insert i r) rel (h.insert i r) w bs zs blocks := by
  have inc : Seed.Contains f (f.insert i r) := Divide.include_insert (fun m => by
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact fresh (Finmap.mem_of_lookup_eq_some (a.contains _ _ lk))) _
  induction a with
  | nil => exact .nil
  | ordinary _ data model off ih =>
    rw [Finmap.mem_insert,not_or] at fresh
    rw [Finmap.insert_insert_of_ne _ (Ne.symm fresh.1)]
    exact .ordinary (ih fresh.2) ⟨data.low.mono inc,data.high.mono inc,
      fun _ _ lk => inc _ _ (data.sub _ _ lk),data.closed,data.tree⟩ model
      (fun m => (Finmap.mem_insert.mp m).elim (Ne.symm fresh.1) off)
  | skip _ rows ih =>
    obtain ⟨more,off⟩ := rows.insert fresh r
    exact .skip (ih off) more
  | pair _ rows ready ends ih =>
    obtain ⟨more,off⟩ := rows.insert fresh r
    exact .pair (ih off) more ready ends

def sweep (bs : List (SiteBand S T H)) (p : Option (EdgeEquality S T H))
    (acc : List (SiteBand S T H)) := (bs.foldl (fun a b => pushBand b a) (p,acc)).2

theorem CoalescingStack.barrier (a : CoalescingStack mode f rel h w bs zs blocks)
    (bar : Barrier h w) (p : Option (EdgeEquality S T H)) (acc : List (SiteBand S T H)) :
    sweep bs p acc = sweep bs none acc := by
  cases a with
  | nil | ordinary => rfl
  | skip _ rows | pair _ rows => exact (rows.bounds.2.2.1 bar).elim

theorem PendingRows.barrier {hi n g v} (a : PendingRows hi g v n h w none) :
    Barrier h w := by
  generalize eq : (none : Option BandJob) = job at a
  induction a with
  | stop b => exact b
  | pair => contradiction
  | cuts _ _ _ ih => exact ih eq

theorem sweep_cuts (xs : List (ℝ × ℝ)) (bs acc : List (SiteBand S T H)) (p : Option (EdgeEquality S T H)) :
    sweep (cutBands xs ++ bs) p acc = sweep bs p acc := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
