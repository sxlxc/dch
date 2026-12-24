module

public import DCH.Kinetic.CurrentDelete

/-! Public kinetic-heap traces. Each label records the time of the actual
operation, and each query label records its returned minimizer. A single
constant bounds every mixed trace using pre-operation live sizes. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

structure Frame {H} (A : Instance H logBudget) where
  data : CurrentHeap H
  lines : Finset Point
  last : Option ℝ
  valid : data.Rep A lines last

inductive Operation where
  | insert (p : Point)
  | erase (p : Point)
  | query (time : ℝ) (answer : Option Point)

def Frame.empty {H} (A : Instance H logBudget) : Frame A :=
  ⟨.empty A none,∅,none,(CurrentHeap.empty_ok A none).1⟩

inductive Step {H} (A : Instance H logBudget) : Frame A → Operation × ℕ → Frame A → Prop
  | insert (s : Frame A) (p : Point) (fresh : p ∉ s.lines) :
      Step A s (.insert p,(s.data.insert A p).time)
        ⟨(s.data.insert A p).ret,Insert.insert p s.lines,s.last,(CurrentHeap.insert_ok A s.valid fresh).1⟩
  | erase (s : Frame A) (p : Point) (present : p ∈ s.lines) :
      Step A s (.erase p,(s.data.erase A p).time)
        ⟨(s.data.erase A p).ret,s.lines.erase p,s.last,(CurrentHeap.erase_ok A s.valid present).1⟩
  | query (s : Frame A) (u : ℝ) (later : MonotoneTime s.last u) :
      Step A s (.query u (s.data.query A u).ret.2,(s.data.query A u).time)
        ⟨(s.data.query A u).ret.1,s.lines,some u,(CurrentHeap.query_ok A s.valid u later).1⟩

def calls {H} (A : Instance H logBudget) : Cslib.LTS (Frame A) (Operation × ℕ) := ⟨Step A⟩

def budget {H} {A : Instance H logBudget} (s : Frame A) : Operation → ℕ
  | .insert _ | .erase _ => logBudget s.lines.card
  | .query .. => 1

/-- The domain of legal calls contains every fresh insertion, present
deletion and query at or after the most recent time. -/
def Total {H} (A : Instance H logBudget) := ∀ (s : Frame A),
  (∀ p ∉ s.lines, ∃ n v, (calls A).Tr s (.insert p,n) v) ∧
  (∀ p ∈ s.lines, ∃ n v, (calls A).Tr s (.erase p,n) v) ∧
  (∀ u, MonotoneTime s.last u → ∃ ans n v, (calls A).Tr s (.query u ans,n) v)

theorem calls_total {H} (A : Instance H logBudget) : Total A := fun s =>
  ⟨fun p fresh => ⟨_,_,.insert s p fresh⟩,fun p present => ⟨_,_,.erase s p present⟩,
    fun u later => ⟨_,_,_,.query s u later⟩⟩

def Result {H} {A : Instance H logBudget} (s : Frame A) : Operation → Frame A → Prop
  | .insert p, v => v.lines = Insert.insert p s.lines ∧ v.last = s.last
  | .erase p, v => v.lines = s.lines.erase p ∧ v.last = s.last
  | .query u ans, v => v.lines = s.lines ∧ v.last = some u ∧ Minimum s.lines u ans

theorem calls_correct {H} {A : Instance H logBudget} {s v : Frame A} {op n}
    (tr : (calls A).Tr s (op,n) v) : Result s op v := by
  cases tr with
  | insert => exact ⟨rfl,rfl⟩
  | erase => exact ⟨rfl,rfl⟩
  | query u later => exact ⟨rfl,rfl,(CurrentHeap.query_ok A s.valid u later).2.1⟩

theorem calls_step_credit {H} {A : Instance H logBudget} {s v : Frame A} {op n}
    (tr : (calls A).Tr s (op,n) v) :
    n+v.data.credit A ≤ s.data.credit A + 64*(A.factor+1)*budget s op := by
  cases tr with
  | insert p fresh => exact (CurrentHeap.insert_ok A s.valid fresh).2
  | erase p present => exact (CurrentHeap.erase_ok A s.valid present).2
  | query u later =>
    have cost := (CurrentHeap.query_ok A s.valid u later).2.2
    change (s.data.query A u).time + (s.data.query A u).ret.1.credit A ≤ _ + 64*(A.factor+1)*1
    omega

theorem calls_trace_cost {H} {A : Instance H logBudget} {v : Frame A} {ops states}
    (run : CostedTrace (calls A) (Frame.empty A) ops v states) :
    traceTime ops ≤ 64*(A.factor+1)*traceBudget budget states ops := by
  have h := potential_trace (calls := calls A) (Φ := fun s => s.data.credit A) (budget := budget)
    (fun _ _ _ _ tr => calls_step_credit tr) run
  have initial := (CurrentHeap.empty_ok A none).2
  change _ + _ ≤ (CurrentHeap.empty A none).credit A + _ at h
  omega

/-- Functional version of Theorem 6, relative to the primary Join--Delete
block contract. All secondary heaps and both levels of rebuilding are
provided by the construction. Space counts records retained between calls. -/
theorem optimal_of_primary {K} (P : Primary K) :
    let A := historicalKineticHeap P
    Total A ∧
    (∀ {s v : Frame A} {op n}, (calls A).Tr s (op,n) v → Result s op v) ∧
    ∃ C : ℕ, (∀ s : Frame A, s.data.space A ≤ C*(s.lines.card+1)) ∧
      ∀ {v ops states}, CostedTrace (calls A) (Frame.empty A) ops v states →
        traceTime ops ≤ C*traceBudget budget states ops := by
  let A := historicalKineticHeap P
  refine ⟨calls_total A,fun tr => calls_correct tr,64*(A.factor+1),fun s => ?_,fun tr => calls_trace_cost tr⟩
  exact (CurrentHeap.space_ok A s.valid).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 64)))

end DCH.Kinetic
