module

public import DCH.Parametric.ErasureHistory
public import DCH.Parametric.CostTrace

/-! Every expensive secondary replacement in a mixed epoch comes from
an actual old neighbor or a forced event in a legal witness history.
This uses the actual public calls, including their intermediate joins. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance IntervalTree.Ledger
open scoped Classical

theorem Trace.append {σ ops rep φ C H D j} {hs : Merger.Spec (σ:=σ) ops rep φ C} {A : Instance H D}
    {s u v : Frame hs A j} {xs ys ps qs m n a b k l}
    (first : Trace s xs ps m a k u) (last : Trace u ys qs n b l v) :
    Trace s (xs++ys) (ps++qs) (m+n) (a+b) (k+l) v := by
  induction first with
  | nil => simpa using last
  | cons step tail ih => simpa only [List.append_assoc,Nat.add_assoc] using Trace.cons step (ih last)

theorem endPop_append (w : Population) (cs ds : List Mutation) : endPop w (cs++ds)=endPop (endPop w cs) ds := by
  induction cs generalizing w with | nil => rfl | cons c cs ih => exact ih _

def moves (stride : ℕ) (w : Population) (cs : List Mutation) := ((compile stride (w.history cs)).map Event.cost).sum

theorem moves_append (stride : ℕ) (w : Population) (cs ds : List Mutation) :
    moves stride w (cs++ds)=moves stride w cs+moves stride (endPop w cs) ds := by
  simp only [moves,history_append,compile,List.flatMap_append,List.map_append,List.sum_append]

theorem moves_erase (stride : ℕ) (w : Population) (S : Finset Point) (p : Point) (keep : Finset Point) (spans : Point→Set ℝ) :
    moves stride w [.erase S p,.place keep spans]=(resurfacingMoves S w.retained p w.span).length := by
  have force (ps : List Point) : ((compile stride (ps.map (fun q => (0,Update.force q)))).map Event.cost).sum=ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,compile_cons,Update.events,List.singleton_append,List.sum_cons,Event.cost,List.length_cons,ih];omega
  simp [moves,Population.history,Population.updates,compile_cons,Update.events,Event.cost,force]

theorem fails_append {V E} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Mutable V) (cs ds : List SecondaryCall) :
    SecondaryCall.sumFails hp point tag j s (cs++ds)=SecondaryCall.sumFails hp point tag j s cs+
      SecondaryCall.sumFails hp point tag j (SecondaryCall.run hp point tag j s cs).ret ds := by
  induction cs generalizing s with
  | nil => simp [SecondaryCall.sumFails,SecondaryCall.run]
  | cons c cs ih => simp only [List.cons_append,SecondaryCall.sumFails,SecondaryCall.run,ih,Nat.add_assoc]

theorem state_append {V E} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Mutable V) (cs ds : List SecondaryCall) :
    (SecondaryCall.run hp point tag j s (cs++ds)).ret=(SecondaryCall.run hp point tag j (SecondaryCall.run hp point tag j s cs).ret ds).ret := by
  induction cs generalizing s with | nil => rfl | cons c cs ih => exact ih _

namespace Dynamic
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

theorem CostTrace.witness {s : Dynamic hs A hp point tag j} {ps d calls time primary}
    (r : CostTrace s ps d calls time primary) :
    (SecondaryCall.run hp point tag j (Maintenance.start hp) calls).ret=s.index ∧
    ∃ base w cs, w.blocks=∅ ∧ Trace (Frame.empty hs A j base) cs ps d primary (calls.map SecondaryCall.chunks).sum s.outer ∧
      SpanLegal w cs ∧ Tracked s (endPop w cs) ∧ ∀ stride,
      SecondaryCall.sumFails hp point tag j (Maintenance.start hp) calls ≤ moves stride w cs+2*d := by
  induction r with
  | start base =>
    obtain ⟨w,empty,tracked⟩ := empty_tracked (hs:=hs) (A:=A) (hp:=hp) (point:=point) (tag:=tag) (j:=j) base
    exact ⟨rfl,base,w,[],empty,.nil _,trivial,tracked,fun _=>le_rfl⟩
  | @add s ps d calls t primary r p big room fresh ticket ih =>
    obtain ⟨actual,base,w,cs,empty,run,geo,tracked,paid⟩ := ih
    let z := s.outer.add p big room fresh
    obtain ⟨zero,ds,lace,guard,rep⟩ := insert_witness s p big room fresh ticket _ tracked
    let change_ := Change.singleton p::ds
    have one := Step.add s.outer p big room fresh ds lace
    have end_ := run.append (Trace.cons one (Trace.nil _))
    refine ⟨?_,base,w,cs++change_,empty,?_,(span_append ..).mpr ⟨geo,guard⟩,?_,?_⟩
    · rw [state_append,actual];exact z.data.applied hp point tag j s.index
    · simp only [List.append_nil,Nat.add_zero,List.map_append,List.sum_append,((s.outer.add p big room fresh).data.measures tag).1] at end_ ⊢;exact end_
    · rw [endPop_append];exact rep
    · intro stride;rw [fails_append,actual,zero,Nat.add_zero,moves_append];have := paid stride;omega
  | @erase s ps d calls t primary r i c lookup alive big mon ih =>
    obtain ⟨actual,base,w,cs,empty,run,geo,tracked,paid⟩ := ih
    let z := s.outer.erase i c lookup alive big mon
    let S := (s.outer.epoch.head.blocks.get c.slot).lines
    obtain ⟨cost,keep,span,guard,rep⟩ := erase_witness s i c lookup alive big mon _ tracked
    let changes := [Change.erase S c.line,.place keep span]
    have one := Step.erase s.outer i c lookup alive big mon
    have two := Step.place z.after keep span
    have end_ := run.append (Trace.cons one (Trace.cons two (Trace.nil _)))
    refine ⟨?_,base,w,cs++changes,empty,?_,(span_append ..).mpr ⟨geo,guard⟩,?_,?_⟩
    · rw [state_append,actual];exact z.data.applied hp point tag j s.index
    · simp only [List.append_nil,Nat.add_zero,List.map_append,List.sum_append,((s.outer.erase i c lookup alive big mon).data.measures tag).1] at end_ ⊢;exact end_
    · rw [endPop_append];exact rep
    · intro stride;rw [fails_append,actual,moves_append,moves_erase]
      have := paid stride
      change SecondaryCall.sumFails hp point tag j s.index (z.data.calls tag)≤(resurfacingMoves S (endPop w cs).retained c.line (endPop w cs).span).length+2 at cost
      dsimp only [z] at cost;omega

theorem CostTrace.forced {s : Dynamic hs A hp point tag j} {ps d calls t primary}
    (r : CostTrace s ps d calls t primary) (big : 256≤j) (b : ℕ) :
    let stride := rankBudget j/(b+1)+1
    SecondaryCall.sumFails hp point tag j (Maintenance.start hp) calls ≤ 2*ps.length*b+2*stride*d+2*d ∧
      (calls.map SecondaryCall.chunks).sum≤7*(ps.length+d) ∧ primary≤ps.length*Frame.addFee hs A j+d*Frame.eraseFee hs A j := by
  obtain ⟨_,base,w,cs,empty,real,geo,_,paid⟩ := r.witness
  obtain ⟨forced,issues,work⟩ := forced_and_issues hs A real w empty geo big b
  exact ⟨(paid _).trans (Nat.add_le_add_right forced _),issues,work⟩

end Dynamic
end DCH.Parametric.Outer.Catalog
