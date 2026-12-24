module

public import DCH.Parametric.CatalogFrame

/-! Mixed executions of actual catalog calls. The same execution
controls physical time, all fresh chunks and forced resurfacing moves.
The query-side precondition concerns only the resident storage spans. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog

open Kinetic Tournament ChainTree BlockState IntervalTree.Ledger
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ → ℕ} {j : ℕ} {hs : Merger.Spec ops rep φ C} {A : Instance H D}

inductive Step : Frame hs A j → List Mutation → List Point → ℕ → ℕ → ℕ → Frame hs A j → Prop
  | add (s : Frame hs A j) (p : Point) (big : 256≤j) (room : s.epoch.count+1≤2^(j+1)) (fresh : p ∉ s.epoch.lines)
      (cs : List Mutation) (lace : Laced (s.add p big room fresh).data.primary.births cs) :
      Step s (.singleton p::cs) [p] 0 (s.store.add hs (degree j) (rankBudget j) p).time
        (s.add p big room fresh).data.issues (s.add p big room fresh).after
  | erase (s : Frame hs A j) (i : Address) (c : Cell (epochHeight j)) (lookup : s.epoch.head.directory.cells i=some c)
      (live : c.live=true) (big : 256≤j) (mon : Monotone D) :
      Step s [.erase (s.epoch.head.blocks.get c.slot).lines c.line] [] 1
        (s.store.remove hs (rankBudget j) s.epoch.valid.2.2 i).time (s.erase i c lookup live big mon).data.issues
        (s.erase i c lookup live big mon).after
  | place (s : Frame hs A j) (keep : Finset Point) (span : Point → Set ℝ) :
      Step s [.place keep span] [] 0 0 0 s

inductive Trace : Frame hs A j → List Mutation → List Point → ℕ → ℕ → ℕ → Frame hs A j → Prop
  | nil (s : Frame hs A j) : Trace s [] [] 0 0 0 s
  | cons {s u v cs tail ps more d e t work k issued}
      (first : Step s cs ps d t k u) (next : Trace u tail more e work issued v) :
      Trace s (cs++tail) (ps++more) (d+e) (t+work) (k+issued) v

theorem step_bounds {s v : Frame hs A j} {cs ps d time k} (step : Step s cs ps d time k v) :
    (∃ w, Call hs A j s.epoch cs ps d w v.epoch) ∧
      time+v.timeBank ≤ s.timeBank+ps.length*Frame.addFee hs A j+d*Frame.eraseFee hs A j ∧
      k*rankBudget j+v.chunkBank ≤ s.chunkBank+(ps.length+d)*(7*rankBudget j) := by
  cases step with
  | add p big room fresh cs lace =>
    let z := s.add p big room fresh
    exact ⟨⟨_,z.call cs lace⟩,by simpa using z.work,by simpa using z.issued⟩
  | erase i c lookup alive big mon =>
    let z := s.erase i c lookup alive big mon
    exact ⟨⟨_,z.call⟩,by simpa using z.work,by simpa using z.issued⟩
  | place held span => exact ⟨⟨_,.place _ held span⟩,by simp,by simp⟩

theorem trace_bounds {s v : Frame hs A j} {cs ps d time k} (run : Trace s cs ps d time k v) :
    (∃ w, Run hs A j s.epoch cs ps d w v.epoch) ∧
      time+v.timeBank ≤ s.timeBank+ps.length*Frame.addFee hs A j+d*Frame.eraseFee hs A j ∧
      k*rankBudget j+v.chunkBank ≤ s.chunkBank+(ps.length+d)*(7*rankBudget j) := by
  induction run with
  | nil s => exact ⟨⟨_,.nil _⟩,by simp,by simp⟩
  | @cons s u v cs tail ps more d e t work k out one next ih =>
    obtain ⟨⟨a,left⟩,lcost,lissue⟩ := step_bounds one
    obtain ⟨⟨b,right⟩,rcost,rissue⟩ := ih
    refine ⟨⟨a+b,.cons left right⟩,?_,?_⟩ <;>
      simp only [List.length_append,Nat.add_mul] at * <;> omega

theorem epoch_bounds (hs : Merger.Spec ops rep φ C) (A : Instance H D) (j base : ℕ)
    {v : Frame hs A j} {cs ps d time k} (run : Trace (Frame.empty hs A j base) cs ps d time k v) :
    time ≤ ps.length*Frame.addFee hs A j+d*Frame.eraseFee hs A j ∧ k≤7*(ps.length+d) := by
  obtain ⟨_,work,pieces⟩ := trace_bounds run
  obtain ⟨z,y⟩ := Frame.empty_banks hs A j base
  rw [z,Nat.zero_add] at work; rw [y,Nat.zero_add] at pieces
  have positive : 0<rankBudget j := Nat.add_pos_left (by decide) _
  have n : k*rankBudget j ≤ (7*(ps.length+d))*rankBudget j := by
    rw [Nat.mul_comm 7 _,Nat.mul_assoc]
    exact (Nat.le_add_right ..).trans pieces
  exact ⟨(Nat.le_add_right ..).trans work,Nat.le_of_mul_le_mul_right n positive⟩

theorem forced_and_issues (hs : Merger.Spec ops rep φ C) (A : Instance H D) {j base : ℕ}
    {v : Frame hs A j} {cs ps d time k} (run : Trace (Frame.empty hs A j base) cs ps d time k v)
    (w : Population) (empty : w.blocks=∅) (geo : SpanLegal w cs) (big : 256≤j) (b : ℕ) :
    let stride := rankBudget j/(b+1)+1
    ((compile stride (w.history cs)).map Event.cost).sum ≤ 2*ps.length*b+2*stride*d ∧
      k ≤ 7*(ps.length+d) ∧ time ≤ ps.length*Frame.addFee hs A j+d*Frame.eraseFee hs A j := by
  obtain ⟨_,proj⟩ := (trace_bounds run).1
  obtain ⟨paid,issues⟩ := epoch_bounds hs A j base run
  exact ⟨forced_of_spans hs A proj w empty geo big b,issues,paid⟩

end DCH.Parametric.Outer.Catalog
