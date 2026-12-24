module

public import DCH.IntervalTree.SymbolicTransaction
import Mathlib.Tactic

/-! The same symbolic heap serves every online operation. The finite
specialization in the proof is chosen after the operations have run.
Both published histories and addressed external erasures are included. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Cslib.Algorithms.Lean BTree Parametric Filter Maintenance
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

inductive Call
  | publish (gone : List ℕ) (reports : List Report)
  | erase (i : ℕ)

def Call.real (v : Point→Point) (tag : Point→ℕ) (η : ℝ) : Call → SecondaryCall
  | .publish old rs => .publish old (rs.map (Report.real v tag η))
  | .erase i => .erase i

def Call.reports : Call → List Report | .publish _ rs => rs | .erase _ => []

def Call.exec (hp : VerticalHeap H D) (point : ℕ→Point) (exp ticket : Point→ℕ) (j : ℕ) (s : Symbolic.Mutable H) :
    Call → Run (Symbolic.Mutable H)
  | .publish old rs => Symbolic.transact hp point exp ticket (Kinetic.degree j) s old rs
  | .erase i =>
    let next := BucketMemory.erase hp point s.db i
    ⟨⟨{s with db := next.ret},next.time+1⟩,next.time+1⟩

theorem Call.exec_real (hp : VerticalHeap H D) (point : ℕ→Point) (tag ticket : Point→ℕ)
    (v : ℝ→Point→Point) (getId : ℝ→Point→ℕ) (j : ℕ) (s : Symbolic.Mutable H) (c : Call)
    (good : ∀ r ∈ c.reports, ∀ᶠ η in PositiveLimit, r.Ordered tag η ∧ r.Tickets (v η) (getId η) ticket) :
    let z := c.exec hp point (powers tag) ticket j s
    priced z ∧ ∀ᶠ η in PositiveLimit, (c.real (v η) tag η).exec hp point (getId η) j (s.real tag η) =
      z.ret.specialize (Symbolic.Mutable.real tag η) := by
  cases c with
  | publish old rs => exact transact_real hp point tag ticket v getId _ s old rs good
  | erase i => exact ⟨unit_price _,Eventually.of_forall fun _ => rfl⟩

def run (hp : VerticalHeap H D) (point : ℕ→Point) (exp ticket : Point→ℕ) (j : ℕ) (s : Symbolic.Mutable H) :
    List Call → Run (Symbolic.Mutable H)
  | [] => ⟨⟨s,0⟩,0⟩
  | c::cs =>
    let a := c.exec hp point exp ticket j s
    let b := run hp point exp ticket j a.ret.data cs
    ⟨⟨b.ret.data,a.ret.clock+b.ret.clock⟩,a.time+b.time⟩

theorem run_real (hp : VerticalHeap H D) (point : ℕ→Point) (tag ticket : Point→ℕ)
    (v : ℝ→Point→Point) (getId : ℝ→Point→ℕ) (j : ℕ) (s : Symbolic.Mutable H) (cs : List Call)
    (good : ∀ c ∈ cs, ∀ r ∈ c.reports, ∀ᶠ η in PositiveLimit, r.Ordered tag η ∧ r.Tickets (v η) (getId η) ticket) :
    let z := run hp point (powers tag) ticket j s cs
    priced z ∧ ∀ᶠ η in PositiveLimit, SecondaryCall.run hp point (getId η) j (s.real tag η)
      (cs.map (Call.real (v η) tag η)) = z.ret.specialize (Symbolic.Mutable.real tag η) := by
  induction cs generalizing s with
  | nil => exact ⟨Nat.zero_le _,Eventually.of_forall fun _ => rfl⟩
  | cons c cs ih =>
    let a := c.exec hp point (powers tag) ticket j s
    let b := run hp point (powers tag) ticket j a.ret.data cs
    obtain ⟨atime,asp⟩ := c.exec_real hp point tag ticket v getId j s (good c List.mem_cons_self)
    obtain ⟨btime,bsp⟩ := ih a.ret.data (fun x hx => good x (List.mem_cons_of_mem _ hx))
    constructor
    · change a.time+b.time ≤ multiplier*(a.ret.clock+b.ret.clock)
      rw [Nat.mul_add]; exact Nat.add_le_add atime btime
    filter_upwards [asp,bsp] with η first tail
    change _ = a.ret.specialize _ at first
    simp only [List.map_cons,SecondaryCall.run,first,Measured.specialize,tail]
    rfl

/-- Historical windows may refer to lines from any former block.
Disjoint prefixes and repeated raw slopes need no extra promise.
The witnesses consist of the actual reported chain boundaries. -/
def Call.From (S : Finset Point) (c : Call) := ∀ r ∈ c.reports,
  ∃ B ⊆ S, ∃ pre post cs, UpperChain B=pre++cs.flatten++post ∧ (∀ p ∈ cs, p≠[]) ∧
    r ∈ (describe pre.getLast? post.head? cs).ret

theorem run_separated (hp : VerticalHeap H D) (point : ℕ→Point) (tag ticket : Point→ℕ)
    (j : ℕ) (s : Symbolic.Mutable H) (cs : List Call) (S : Finset Point) (ht : Set.InjOn tag S)
    (source : ∀ c ∈ cs, c.From S) :
    let z := run hp point (powers tag) ticket j s cs
    priced z ∧ ∀ᶠ η in PositiveLimit, PairSeparated (↑(S.image (lift (serialError tag) η)) : Set Point) ∧
      SecondaryCall.run hp point ticket j (s.real tag η)
        (cs.map (Call.real id tag η))=z.ret.specialize (Symbolic.Mutable.real tag η) := by
  obtain ⟨price,same⟩ := run_real hp point tag ticket (fun _ => id) (fun _ => ticket) j s cs (by
    intro c hc r hr
    obtain ⟨B,sub,pre,post,xs,seq,nz,mem⟩ := source c hc r hr
    filter_upwards [describe_ordered S tag ht] with η bound
    exact ⟨bound.2 B sub pre post xs seq nz r mem,fun _ _ => rfl⟩)
  exact ⟨price,(lifted_pair_separation S tag ht).and same⟩

end DCH.IntervalTree.Sentinels.Symbolic
