module
public import DCH.Unified.Merger.TwoPhaseEngine.WingStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open ColumnRay SymbolicApply FingerTree24Mut Set
namespace Wing
variable {s : State} {h : Heap} {east : Bool} {w : Loc} {τ : Params}
  {T : Finset Point} {H : Finset Shortcut} {a b : Point} {x : ℝ} {n : ℕ}

def left (east : Bool) (a b : Point) := if east then a else b
def right (east : Bool) (a b : Point) := if east then b else a
def Arc (east : Bool) (T : Finset Point) (H : Finset Shortcut) (a b : Point) :=
  Adjacent (ClippedChain T H) (left east a b) (right east a b)

def Before (east : Bool) (a : Point) (x : ℝ) := if east then a.1 ≤ x else x < a.1
def zone (east : Bool) (a : Point) (x : ℝ) := if east then Icc a.1 x else Icc x a.1
def Budget (east : Bool) (T : Finset Point) (H : Finset Shortcut) (a : Point) (x : ℝ)
    (n : ℕ) := ∀ ys : List Point, ys.Pairwise (fun u v => u.1 < v.1) →
    (∀ z ∈ ys, z ∈ ClippedChain T H ∧ z.1 ∈ zone east a x) → ys.length ≤ n

theorem Budget.pos (bound : Budget east T H a x n) (m : a ∈ ClippedChain T H)
    (lt : Before east a x) : 0 < n := by
  have le := bound [a] (by simp) (by
    simp only [List.mem_singleton,forall_eq,m,true_and]
    cases east <;> simp [zone,Before] at lt ⊢ <;> first | assumption | exact le_of_lt lt)
  exact le

theorem Budget.step (bound : Budget east T H a x (n+1)) (arc : Arc east T H a b)
    (lt : Before east a x) : Budget east T H b x n := by
  intro ys ord points
  cases east
  · change Adjacent _ b a at arc
    have between (z) (m : z ∈ ys) : z.1 ∈ Icc x b.1 := (points z m).2
    have inc : (ys ++ [a]).Pairwise (fun u v => u.1 < v.1) := by
      rw [List.pairwise_append]
      exact ⟨ord,by simp,by simpa using fun z m => (between z m).2.trans_lt arc.2.2.1⟩
    have le := bound _ inc (by
      intro z mz
      rcases List.mem_append.mp mz with m|m
      · exact ⟨(points z m).1,(between z m).1,(between z m).2.trans arc.2.2.1.le⟩
      rw [List.mem_singleton.mp m]
      exact ⟨arc.2.1,le_of_lt lt,le_rfl⟩)
    simpa using le
  change Adjacent _ a b at arc
  have between (z) (m : z ∈ ys) : z.1 ∈ Icc b.1 x := (points z m).2
  have inc : (a::ys).Pairwise (fun u v => u.1 < v.1) :=
    List.pairwise_cons.mpr ⟨fun z m => arc.2.2.1.trans_le (between z m).1,ord⟩
  have le := bound _ inc (by
    intro z mz
    rcases List.mem_cons.mp mz with rfl|m
    · exact ⟨arc.1,le_rfl,lt⟩
    exact ⟨(points z m).1,arc.2.2.1.le.trans (between z m).1,(between z m).2⟩)
  simpa using le

theorem neighbor (m : a ∈ ClippedChain T H) (lt : Before east a x)
    (dom : InnerSpan (UpperChain T) x) : ∃ b ∈ ClippedChain T H, Arc east T H a b := by
  let U := discretize T H
  have eq : ClippedChain T H = upperVertices U := by simp only [U,upperVertices,ClippedChain,discretize_exact]
  obtain ⟨⟨l,ml,low⟩,r,mr,high⟩ := (discretize_innerSpan (T:=T) (H:=H) x).mpr dom
  rw [eq] at m
  unfold Arc
  rw [eq]
  cases east
  · obtain ⟨y,my,mx⟩ := ((vertexFinset U).filter (fun z => z.1 < a.1)).exists_max_image
      Prod.fst ⟨l,Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (mem_upperChain.mp ml),low.trans lt⟩⟩
    obtain ⟨mem,less⟩ := Finset.mem_filter.mp my
    have vy := mem_vertexFinset.mp mem
    refine ⟨y,vy,vy,m,less,fun z mz hz => le_of_not_gt fun gt =>
      hz.not_ge (mx z (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr mz,gt⟩))⟩
  obtain ⟨y,my,mn⟩ := ((vertexFinset U).filter (fun z => a.1 < z.1)).exists_min_image
    Prod.fst ⟨r,Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (mem_upperChain.mp mr),lt_of_le_of_lt lt high⟩⟩
  obtain ⟨mem,less⟩ := Finset.mem_filter.mp my
  have vy := mem_vertexFinset.mp mem
  exact ⟨y,vy,m,vy,less,fun z mz hz => mn z (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr mz,hz⟩)⟩

end Wing

end DCH.Unified.Merger.TwoPhaseEngine
