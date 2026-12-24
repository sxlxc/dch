module

public import DCH.Merger.SearchSpineCover
public import DCH.Merger.SearchSpineMerge
public import DCH.Merger.ReversePatchStream
import Mathlib.Tactic

/-! The creation pass reads the two streams, merges them in increasing order and installs a single linked path. Its price depends only on the number of stored searches. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing

theorem forward_sorted (path : Sites table u w) : Ordered path.slots := by
  induction path with
  | done => simp [Sites.slots,Ordered]
  | step cell tail ih =>
    have low := cell.width
    cases cell with
    | reverse => exact ih
    | forward =>
      rw [Sites.slots,Cell.save]
      exact List.pairwise_cons.mpr ⟨fun _ m => low.trans_le (slots_above tail m),ih⟩

theorem back_sorted {bs : List (HeldSegment S K tab)} (ord : ReverseJobs.OrderedBlocks bs) :
    Ordered ((flat bs).map ready) := by
  induction bs with
  | nil => simp [Ordered,flat]
  | cons b bs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    rw [flat_cons,List.map_append]
    refine List.pairwise_append.mpr ⟨(held_line b.cells).sorted,ih rest,?_⟩
    intro u mu v mv
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mu
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mv
    obtain ⟨a,ma,cell⟩ := List.mem_flatMap.mp mj
    have low : a.a.point.1≤j.1.1 := (within a.cells cell).1
    have high : i.1.1<b.b.point.1 := (within b.cells mi).2
    exact (high.trans_le (first a ma)).trans_le low

def Build (front back : Tape) (g : Links.Store) (work : ℕ) :=
  ∃zs time, Merge (packet front).ret (packet back).ret zs time ∧
    g=(Links.insert Links.empty none none zs).ret ∧
    work=(packet front).time+(packet back).time+time+(Links.insert Links.empty none none zs).time+4

theorem create (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) :
    ∃g work,Build path.slots (flat other.blocks) g work ∧ Resident g path other ∧
      work+5*count path other=39*count path other+12 := by
  obtain ⟨xs,both⟩ := cover path other
  obtain ⟨t,act⟩ := merge (forward_sorted path) (back_sorted (layout path other).sorted)
    both.1.sorted both.2
  obtain ⟨valid,bill⟩ := Links.build _ both.1.sorted.unique
  refine ⟨_,_,⟨xs,t,?_,rfl,rfl⟩,⟨xs,both,valid⟩,?_⟩
  · rw [(prepare _).1,(prepare _).1,ordinary]
    exact act
  · have paid := act.paid.1
    have len := both.length
    simp only [count,held,List.length_map] at len ⊢
    rw [(prepare _).2,(prepare _).2]
    omega

end Spine
end DCH.Merger.ReversePatch
