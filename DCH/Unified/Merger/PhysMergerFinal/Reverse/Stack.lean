module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Pieces
import Mathlib.Tactic

/-! An exact coalescing stack with closed, possibly joined, stationary
splitters. The last index records the descriptor addresses in tape order. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine Decode ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

variable {S T : Finset Point} {H D : Finset Shortcut}
    {tab : CandidateTable T} {blocks : List (HeldSegment S D tab)}

def pinsFor (j : BandJob) := boundaryIds j.lo ++ boundaryIds j.hi

inductive Stack (mode : BandJob → HeldSegment S D tab → Prop) (f : Heap)
    (rel : SiteBand S T H → SiteData → Prop) :
    Heap → Word → List (SiteBand S T H) → List SiteData → List (HeldSegment S D tab) → List ℕ → Prop
  | nil : Stack mode f rel f .nil [] [] [] []
  | ordinary {h w bs zs blocks pins a b p z}
      (tail : Stack mode f rel h w bs zs blocks pins) (cell : Body f z)
      (model : rel (.ordinary (.normal a b)) z) (fresh : z.addr ∉ h) :
      Stack mode f rel (h.insert z.addr (siteRow z p w)) (.ptr z.addr)
        (.ordinary (.normal a b) :: bs) (z::zs) blocks pins
  | skip {g v h w raw bs zs blocks pins}
      (tail : Stack mode f rel h w bs zs blocks pins)
      (rows : ReverseBatch g v raw h w none) :
      Stack mode f rel g v (raw ++ bs) zs blocks pins
  | pair {g v h w raw bs zs blocks pins j block e r}
      (tail : Stack mode f rel h w bs zs blocks pins)
      (rows : ReverseBatch g v raw h w (some (e,r,j)))
      (ready : mode j block) (ends : Seeding.columns block = (e.point.1,r.point.1)) :
      Stack mode f rel g v (raw ++ bs) zs (block::blocks) (pins ++ pinsFor j)

variable {mode : BandJob → HeldSegment S D tab → Prop} {f h g : Heap}
    {rel : SiteBand S T H → SiteData → Prop} {w v : Word}
    {raw bs : List (SiteBand S T H)} {zs : List SiteData} {pins : List ℕ}
    {e r : EdgeEquality S T H} {j : BandJob}

theorem Stack.contains (a : Stack mode f rel h w bs zs blocks pins) :
    Seed.Contains f h := by
  induction a with
  | nil => exact fun _ _ lk => lk
  | ordinary _ _ _ fresh ih => exact fun _ _ lk => Divide.include_insert fresh _ _ _ (ih _ _ lk)
  | skip _ rows ih | pair _ rows _ _ ih => exact fun _ _ lk => rows.bounds.1 _ _ (ih _ _ lk)

theorem Stack.insert (a : Stack mode f rel h w bs zs blocks pins) {i : ℕ}
    (fresh : i ∉ h) (r : TieBookWrapper.Row) :
    Stack mode (f.insert i r) rel (h.insert i r) w bs zs blocks pins := by
  have inc : Seed.Contains f (f.insert i r) := Divide.include_insert (fun m => by
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact fresh (Finmap.mem_of_lookup_eq_some (a.contains _ _ lk))) _
  induction a with
  | nil => exact .nil
  | ordinary _ data model off ih =>
    rw [Finmap.mem_insert,not_or] at fresh
    rw [Finmap.insert_insert_of_ne _ (Ne.symm fresh.1)]
    exact .ordinary (ih fresh.2) (data.mono inc) model
      (fun m => (Finmap.mem_insert.mp m).elim (Ne.symm fresh.1) off)
  | skip _ rows ih =>
    obtain ⟨more,off⟩ := rows.insert fresh r
    exact .skip (ih off) more
  | pair _ rows ready ends ih =>
    obtain ⟨more,off⟩ := rows.insert fresh r
    exact .pair (ih off) more ready ends

theorem Stack.barrier (a : Stack mode f rel h w bs zs blocks pins)
    (bar : Barrier h w) (p : Option (EdgeEquality S T H)) (acc : List (SiteBand S T H)) :
    sweep bs p acc = sweep bs none acc := by
  cases a with
  | nil | ordinary => rfl
  | skip _ rows | pair _ rows => exact (rows.bounds.2.2.1 bar).elim

theorem Stack.skip_sweep (tail : Stack mode f rel h w bs zs blocks pins)
    (rows : ReverseBatch g v raw h w none) (acc : List (SiteBand S T H)) :
    sweep (raw ++ bs) none acc = sweep bs none acc := by
  cases rows with
  | cuts | orphan => rfl
  | @flush _ _ _ _ _ e xs rows =>
    cases rows with
    | mk _ _ _ more =>
      change sweep (cutBands xs ++ bs) (some e) acc = _
      rw [sweep_cuts,tail.barrier more.barrier]

theorem Stack.sweep_spec (a : Stack mode f rel h w bs zs blocks pins) :
    ∃ ys : List (SiteBand S T H), (∀ acc, sweep bs none acc = ys ++ acc) ∧
      (ys.filter isForward).Forall₂ rel zs.reverse ∧
      blocks.reverse.map Seeding.columns = ys.filterMap reverseColumns := by
  induction a with
  | nil => exact ⟨[],fun _ => rfl,.nil,rfl⟩
  | skip tail rows ih =>
    obtain ⟨ys,eq,p,q⟩ := ih
    exact ⟨ys,fun acc => (tail.skip_sweep rows acc).trans (eq _),p,q⟩
  | @ordinary _ _ bs _ _ _ l r _ _ _ _ model _ ih =>
    obtain ⟨ys,eq,p,q⟩ := ih
    refine ⟨ys ++ [.ordinary (.normal l r)],fun acc => ?_,?_,?_⟩
    · rw [List.append_assoc];exact eq _
    · rw [List.reverse_cons,List.filter_append]
      apply List.forall₂_reverse_iff.mp
      rw [List.reverse_append,List.reverse_append]
      exact .cons model (List.forall₂_reverse_iff.mpr p)
    rw [List.filterMap_append,q];simp [reverseColumns]
  | @pair _ _ _ _ _ _ _ _ _ _ block e r _ rows _ ends ih =>
    obtain ⟨ys,eq,p,q⟩ := ih
    refine ⟨ys ++ [.reversed (.equality e) (.equality r)],fun acc => ?_,?_,?_⟩
    · rw [rows.pair_sweep,eq,List.append_assoc,List.singleton_append]
    · simpa [isForward] using p
    rw [List.reverse_cons,List.map_append,List.map_singleton,ends,List.filterMap_append,q]
    rfl

theorem Stack.models (a : Stack mode f rel h w bs zs blocks pins) :
    ((interiorBands bs.reverse).filter isForward).Forall₂ rel zs.reverse ∧
      blocks.reverse.map Seeding.columns = (interiorBands bs.reverse).filterMap reverseColumns := by
  obtain ⟨ys,eq,p,q⟩ := a.sweep_spec
  have res : interiorBands bs.reverse = ys := by
    have h := congrArg Prod.snd (scanBands_spec bs.reverse)
    rw [List.reverse_reverse] at h
    apply h.symm.trans
    exact (eq []).trans (List.append_nil _)
  rw [res];exact ⟨p,q⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
