module

public import DCH.Machine

/-! Physical semantics. Each step accepts a fresh address from the environment.
The choice can depend on the entire preceding execution. -/

@[expose] public section
noncomputable section
namespace DCH.PointerMachine

/-- Execute one instruction. Only allocation uses the address argument.
Both the transition relation and the termination predicate enforce freshness. -/
noncomputable def stepAt (M : PointerMachine) (a : ℕ) (s : State M) : Option (State M) :=
  let setReg dst value := Function.update s.reg dst value
  match M.code s.pc with
  | .halt => none
  | .clear dst k => some {s with pc := k, reg := setReg dst .nil}
  | .constant v dst k => some {s with pc := k, reg := setReg dst (.scalar v)}
  | .copy src dst k => some {s with pc := k, reg := setReg dst (s.reg src)}
  | .arithmetic op x y dst k => do
    let .scalar a := s.reg x | none
    let .scalar b := s.reg y | none
    return {s with pc := k, reg := setReg dst (.scalar (op.eval a b))}
  | .equal x y yes no => some {s with pc := if s.reg x = s.reg y then yes else no}
  | .less x y yes no => do
    let .scalar a := s.reg x | none
    let .scalar b := s.reg y | none
    return {s with pc := if a < b then yes else no}
  | .alloc dst k =>
    some {pc := k, reg := setReg dst (.ptr a),
          heap := s.heap.insert a (fun _ => .nil)}
  | .release ptr k => do
    let .ptr a := s.reg ptr | none
    guard (a ∈ s.heap)
    return {s with pc := k, heap := s.heap.erase a}
  | .read ptr f dst k => do
    let .ptr a := s.reg ptr | none
    let record ← s.heap.lookup a
    return {s with pc := k, reg := setReg dst (record f)}
  | .write ptr f src k => do
    let .ptr a := s.reg ptr | none
    let record ← s.heap.lookup a
    return {s with pc := k, heap := s.heap.insert a (Function.update record f (s.reg src))}

/-- All choices lead to a successful return within the specified bounds.
An invalid instruction cannot supply the required successor. -/
def Must (M : PointerMachine) (post : M.State → Prop) (peak : ℕ) : ℕ → M.State → Prop
  | 0, s => s.heap.keys.card ≤ peak ∧ M.code s.pc = .halt ∧ post s
  | n+1, s => s.heap.keys.card ≤ peak ∧ ((M.code s.pc = .halt ∧ post s) ∨
      ∀ a, a ∉ s.heap.keys → ∃ t, M.stepAt a s = some t ∧ Must M post peak n t)

variable {M : PointerMachine} {post : M.State → Prop} {peak n k : ℕ} {s : M.State}

theorem Must.halt (h : M.code s.pc = .halt) (ok : post s) (space : s.heap.keys.card ≤ peak) :
    M.Must post peak n s := by
  cases n
  · exact ⟨space, h, ok⟩
  · exact ⟨space, .inl ⟨h, ok⟩⟩

theorem Must.step (space : s.heap.keys.card ≤ peak)
    (succ : ∀ a, a ∉ s.heap.keys → ∃ t, M.stepAt a s = some t ∧ M.Must post peak n t) :
    M.Must post peak (n+1) s := ⟨space, .inr succ⟩

theorem Must.mono (h : M.Must post peak n s) (le : n ≤ k) : M.Must post peak k s := by
  induction n generalizing k s with
  | zero => rw [Must] at h; exact .halt h.2.1 h.2.2 h.1
  | succ n ih =>
    rw [Must] at h
    rcases h with ⟨b, ⟨halt, ok⟩ | next⟩
    · exact .halt halt ok b
    cases k with
    | zero => omega
    | succ k =>
      refine .step b fun a ha => ?_
      obtain ⟨t, st, m⟩ := next a ha
      exact ⟨t, st, ih m (by omega)⟩

/-- Each allocation may select any address outside the current live heap.
The address argument has no effect on other instructions. -/
def opaqueTransitions (M : PointerMachine) : Cslib.LTS M.State (Fin M.labels) :=
  ⟨fun s pc t => pc = s.pc ∧ ∃ a, a ∉ s.heap.keys ∧ M.stepAt a s = some t⟩

/-- A concrete terminating execution for one sequence of allocation choices. -/
structure OpaqueCall (M : PointerMachine) (initial final : M.State) where
  instructions : List (Fin M.labels)
  states : List M.State
  exec : M.opaqueTransitions.Execution initial instructions final states
  halted : M.code final.pc = .halt

def OpaqueCall.time {M : PointerMachine} {initial final : M.State}
    (call : M.OpaqueCall initial final) := call.instructions.length

def OpaqueCall.space {M : PointerMachine} {initial final : M.State}
    (call : M.OpaqueCall initial final) :=
  call.states.foldl (fun peak s => max peak s.heap.keys.card) 0

variable {t : M.State}

theorem Must.weaken {post' : M.State → Prop} {peak' : ℕ}
    (h : M.Must post peak n s) (ok : ∀ x, post x → post' x) (le : peak ≤ peak') :
    M.Must post' peak' n s := by
  induction n generalizing s with
  | zero =>
    rw [Must] at h
    exact .halt h.2.1 (ok _ h.2.2) (h.1.trans le)
  | succ n ih =>
    rw [Must] at h
    rcases h with ⟨bound, ⟨stop, out⟩ | go⟩
    · exact .halt stop (ok _ out) (bound.trans le)
    refine .step (bound.trans le) fun a ha => ?_
    obtain ⟨u, st, tail⟩ := go a ha
    exact ⟨u, st, ih tail⟩

private theorem Must.path {ops states}
    (h : M.Must post peak n s) (run : M.opaqueTransitions.Execution s ops t states)
    (end_ : M.code t.pc = .halt) :
    post t ∧ ops.length ≤ n ∧ ∀ p, p ≤ peak →
      states.foldl (fun a x => max a x.heap.keys.card) p ≤ peak := by
  induction run generalizing n with
  | refl s =>
    have stop : s.heap.keys.card ≤ peak ∧ post s := by
      cases n with
      | zero => rw [Must] at h; exact ⟨h.1, h.2.2⟩
      | succ n =>
        rw [Must] at h
        rcases h with ⟨b, ⟨_, out⟩ | go⟩
        · exact ⟨b, out⟩
        obtain ⟨_, st, _⟩ := go s.fresh (fresh_not_mem s)
        simp [stepAt, end_] at st
    exact ⟨stop.2, Nat.zero_le _, fun _ hp => max_le hp stop.1⟩
  | @stepL x y z pc ops states link _ ih =>
    obtain ⟨_, a, ha, st⟩ := link
    have live : M.code x.pc ≠ .halt := by
      intro halt
      simp [stepAt, halt] at st
    cases n with
    | zero => rw [Must] at h; exact (live h.2.1).elim
    | succ n =>
      rw [Must] at h
      obtain ⟨space, next⟩ := h
      obtain ⟨u, step, tail⟩ := (next.resolve_left (fun k => live k.1)) a ha
      cases Option.some.inj (step.symm.trans st)
      obtain ⟨result, time, bound⟩ := ih tail end_
      exact ⟨result, Nat.succ_le_succ time, fun _ hp => bound _ (max_le hp space)⟩

theorem Must.check (h : M.Must post peak n s) (call : M.OpaqueCall s t) :
    post t ∧ call.time ≤ n ∧ call.space ≤ peak := by
  obtain ⟨out, time, bound⟩ := h.path call.exec call.halted
  exact ⟨out, time, bound 0 (Nat.zero_le _)⟩

/-- Specializing to the virtual allocator recovers the original step. -/
theorem stepAt_fresh (M : PointerMachine) (s : M.State) : M.stepAt s.fresh s = M.step s := by
  unfold stepAt step
  cases M.code s.pc <;> rfl

/-- The allocator sees all earlier states, newest first, and the current state. -/
abbrev Allocator (M : PointerMachine) :=
  List M.State → (s : M.State) → {a : ℕ // a ∉ s.heap.keys}

/-- Each consecutive pair uses the address selected at that point in the run. -/
def Follows (choose : M.Allocator) : List M.State → List M.State → Prop
  | past, x :: y :: xs =>
    M.stepAt (choose past x).val x = some y ∧ Follows choose (x :: past) (y :: xs)
  | _, _ => True

/-- Universal termination supplies an actual finite call for any online
allocator, including one that changes policy within a call. -/
theorem Must.realize (h : M.Must post peak n s) (choose : M.Allocator) (past : List M.State) :
    ∃ t, ∃ call : M.OpaqueCall s t, Follows choose past call.states ∧
      post t ∧ call.time ≤ n ∧ call.space ≤ peak := by
  suffices ∃ t, ∃ call : M.OpaqueCall s t, Follows choose past call.states by
    obtain ⟨t,call,follow⟩ := this
    exact ⟨t,call,follow,h.check call⟩
  induction n generalizing s past with
  | zero =>
    rw [Must] at h
    exact ⟨s,⟨[],[s],.refl s,h.2.1⟩,trivial⟩
  | succ n ih =>
    rw [Must] at h
    rcases h.2 with ⟨halt,_⟩ | go
    · exact ⟨s,⟨[],[s],.refl s,halt⟩,trivial⟩
    obtain ⟨u,st,tail⟩ := go _ (choose past s).property
    obtain ⟨t,⟨ops,states,run,stop⟩,follow⟩ := ih tail (s :: past)
    refine ⟨t,⟨s.pc :: ops,s :: states,.stepL ⟨rfl,_,(choose past s).property,st⟩ run,stop⟩,?_⟩
    change Follows choose past (s :: states)
    have follows : Follows choose (s :: past) states := follow
    cases run <;> exact ⟨st,follows⟩

end DCH.PointerMachine
