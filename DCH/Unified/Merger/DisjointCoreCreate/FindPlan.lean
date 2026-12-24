module
public import DCH.Unified.Merger.DisjointCoreCreate.FindHunt
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge Back
namespace Find

variable {x : Data} {p q A U V B : Loc} {I J : Inputs} {t : Params}

theorem hunt (pr : Projection x I J t) (z : Witness x p q A U V B t)
    {a u v b : Loc} (l : Consecutive (x.lane p.side) a u) (r : Consecutive (x.lane q.side) v b)
    (lo : X t A ≤ X t a) (hi : X t B ≤ X t b) (cap : X t b ≤ X t q) :
    ∃ n, Hunt x p q u b n ∧ n+2*rank J t p ≤ rank J t a+rank J t b := by
  have l₀ := z.low.trans lo
  have r₀ := z.low.trans (z.between.le.trans hi)
  have c₁ := mono J l₀
  have c₂ := mono J r₀
  by_cases yes : Rise a u v b
  · obtain ⟨left,right,_⟩ := mixed_mem z.pair.mixed
    exact ⟨0,.hit ⟨z.pair.mixed,l,r,(pr.le (pr.links left) (inAll l.mem.1)).mpr l₀,
      (pr.le (inAll r.mem.2) (pr.links right)).mpr cap,yes⟩,by omega⟩
  rcases direction pr z l r lo hi yes with ⟨which,less⟩|⟨which,less⟩
  · have L := sorted pr p.side
    obtain ⟨w,e⟩ := backward L z.pair.left.mem.1 l.mem.1 less
    have low := before L e z.pair.left.mem.1 less
    have dec := strict pr (inAll e.mem.2) (lt pr e)
    obtain ⟨n,walk,bound⟩ := hunt pr z e r low hi cap
    exact ⟨_,.left l r yes which walk,by omega⟩
  have R := sorted pr q.side
  have high := before R r z.pair.right.mem.2 less
  obtain ⟨w,e⟩ := backward R z.pair.right.mem.1 r.mem.1 ((lt pr z.pair.right).trans_le high)
  have dec := strict pr (inAll r.mem.2) (lt pr r)
  obtain ⟨n,walk,bound⟩ := hunt pr z l e lo high ((lt pr r).le.trans cap)
  exact ⟨_,.right l r yes which walk,by omega⟩
termination_by rank J t a + rank J t b
decreasing_by all_goals omega

structure Plan (x : Data) (p q : Loc) (n : ℕ) : Prop where
  link : (p,q) ∈ mixed x.hull
  steps : ∃ u y i j, Consecutive (x.lane p.side) p u ∧ Advance (x.lane p.side) q u y i ∧
    Hunt x p q y q j ∧ i+j ≤ n

theorem plan (pr : Projection x I J t) (e : (p,q) ∈ mixed x.hull) :
    Plan x p q (3*(rank J t q-rank J t p)) := by
  obtain ⟨A,U,V,B,z⟩ := witness pr e
  obtain ⟨ml,mr,_⟩ := mixed_mem e
  have left := pr.side _ (pr.links ml)
  have right := pr.side _ (pr.links mr)
  have L := sorted pr p.side
  have R := sorted pr q.side
  obtain ⟨u,one⟩ := forward L left z.pair.left.mem.2 (z.low.trans_lt (lt pr z.pair.left))
  obtain ⟨a,y,i,run,l,low,stop,bound⟩ :=
    advance (p:=p) pr (pr.links mr) one (z.low.trans_lt (z.between.trans_le z.high))
  have le : X t A < X t y := by
    rcases stop with ge|last
    · exact (z.between.trans_le z.high).trans_le ge
    exact (lt pr z.pair.left).trans_le (last _ z.pair.left.mem.2)
  obtain ⟨v,r⟩ := backward R z.pair.right.mem.1 right ((lt pr z.pair.right).trans_le z.high)
  obtain ⟨j,go,sz⟩ := hunt pr z l r (before L l z.pair.left.mem.1 le) z.high le_rfl
  have := mono J low.le
  exact ⟨e,_,_,i,j,one,run,go,by omega⟩

end Find
end DCH.Unified.Merger.DisjointCoreCreate
