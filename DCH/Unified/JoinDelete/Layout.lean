module

public import DCH.Unified.JoinDelete.Model
import Mathlib.Tactic

/-! Uniform 10-field heap layout, block representation invariant `BlockRep`,
and verified `makeSet` and `reclaim` routines (with zero-allocation stack-less
tree destruction via right-rotation). -/

@[expose] public section
noncomputable section
namespace DCH.Unified.JoinDelete
open PointerMachine HeapFrame Merger Finset FingerTree.Code.Flow
open DCH.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-! ### Register bank convention -/

/-- Total registers used by `PhysJoinDelete M`: `M.regs` merger bank + 24 caller registers. -/
abbrev Regs (M : PhysMerger) : ℕ := M.regs + 24

/-- Public port register `i` (`0..9`) inside the merger bank. -/
def pubReg (M : PhysMerger) (i : Fin 10) : Fin (Regs M) :=
  ⟨i.val, by dsimp [Regs]; have := M.hregs; omega⟩

/-- Caller-owned register `i` (`0..23`), preserved across every `M` call via `Routine.bank 24`. -/
def cReg (M : PhysMerger) (i : Fin 24) : Fin (Regs M) :=
  Fin.natAdd M.regs i

theorem pubReg_ne_cReg (M : PhysMerger) (i : Fin 10) (j : Fin 24) :
    pubReg M i ≠ cReg M j := by
  intro h
  have := congrArg Fin.val h
  simp only [pubReg, cReg, Fin.val_natAdd] at this
  have := M.hregs; omega

theorem cReg_inj (M : PhysMerger) {i j : Fin 24} (h : cReg M i = cReg M j) : i = j := by
  have := congrArg Fin.val h
  simp only [cReg, Fin.val_natAdd] at this
  exact Fin.ext (by omega)

theorem pubReg_castAdd (M : PhysMerger) (i : Fin 10) :
    pubReg M i = Fin.castAdd 24 ⟨i.val, by have := M.hregs; omega⟩ := by
  ext; rfl

/-! ### Proving `dir ∈ owned.keys` for any `PhysMerger` -/

private def stepIter (M : PointerMachine) : ℕ → M.State → Option M.State
  | 0, s => some s
  | n + 1, s => (M.step s).bind (stepIter M n)

private theorem trace_to_iter {M : PointerMachine} {a b : M.State} {k p : ℕ}
    (tr : Trace M a b k p) : ∃ n, stepIter M n a = some b := by
  induction tr with
  | refl _ => exact ⟨0, rfl⟩
  | step st _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simp [stepIter, st, hn]⟩
  | weaken _ _ _ ih => exact ih

private theorem iter_det {M : PointerMachine} :
    ∀ n m (a b c : M.State),
      stepIter M n a = some b → stepIter M m a = some c →
      M.step b = none → M.step c = none → b = c := by
  intro n
  induction n with
  | zero =>
    intro m a b c h1 h2 hb _
    simp only [stepIter, Option.some.injEq] at h1
    subst h1
    cases m with
    | zero => simpa [stepIter] using h2
    | succ m => simp [stepIter, hb] at h2
  | succ n ih =>
    intro m a b c h1 h2 hb hc
    cases hst : M.step a with
    | none => simp [stepIter, hst] at h1
    | some a' =>
      cases m with
      | zero =>
        simp only [stepIter, Option.some.injEq] at h2
        subst h2
        rw [hst] at hc; cases hc
      | succ m =>
        simp only [stepIter, hst, Option.bind_some] at h1 h2
        exact ih m a' b c h1 h2 hb hc

private theorem trace_det {M : PointerMachine} {s t1 t2 : M.State} {k1 p1 k2 p2 : ℕ}
    (h1 : Trace M s t1 k1 p1) (h2 : Trace M s t2 k2 p2)
    (ht1 : M.step t1 = none) (ht2 : M.step t2 = none) : t1 = t2 := by
  obtain ⟨n, hn⟩ := trace_to_iter h1
  obtain ⟨m, hm⟩ := trace_to_iter h2
  exact iter_det n m s t1 t2 hn hm ht1 ht2

private theorem trace_start_card {M : PointerMachine} {a b : M.State} {k p : ℕ}
    (tr : Trace M a b k p) : a.heap.keys.card ≤ p := by
  induction tr with
  | refl _ => exact le_rfl
  | step _ _ _ => exact le_max_left ..
  | weaken _ _ hp ih => exact ih.trans hp

private theorem guard_trace {P : Routine R F} {D : Finset ℕ} {a b : P.machine.State} {k p : ℕ}
    (tr : Trace P.machine a b k p) (ok : Protection.Guard D (Protection.data a)) :
    Protection.Guard D (Protection.data b) := by
  induction tr with
  | refl _ => exact ok
  | step st _ ih => exact ih (Protection.step ok st).1
  | weaken _ _ _ ih => exact ih ok

private def renPtr (d2 : ℕ) : Word → Word
  | .nil => .nil
  | .scalar v => .scalar v
  | .ptr _ => .ptr d2

private theorem physMerger_dir_mem_of_nonempty (M : PhysMerger) {d : Directory} {dir : ℕ}
    {I : Inputs} {loc : LocatorTable} {phi : ℕ} {owned : Rows 10}
    (hrep : M.Rep d dir I loc phi owned) (hne : owned.keys.Nonempty) : dir ∈ owned.keys := by
  by_contra hnot
  let reg : Fin M.regs → Word := Function.update (fun _ => .nil) ⟨9, by have := M.hregs; omega⟩ (.ptr dir)
  let s : Store M.regs 10 := ⟨reg, owned⟩
  have hheap : s.heap = owned ∪ ∅ := by ext i; simp [s]
  have hdis : owned.Disjoint (∅ : Rows 10) := fun _ _ h => (Finmap.notMem_empty h).elim
  have hr9 : s.reg ⟨9, by have := M.hregs; omega⟩ = .ptr dir := by simp [s, reg]
  obtain ⟨t, _, ⟨last, _, tr⟩, htHeap, _⟩ :=
    M.reclaim_runs d dir I loc phi s owned ∅ hrep hheap hdis hr9
  have hguard : Protection.Guard owned.keys (Protection.data (M.reclaim.state M.reclaim.first s)) := by
    refine ⟨fun _ ha => ha, ?_, ?_⟩
    · intro (r : Fin M.regs) a ha eq
      change reg r = .ptr a at eq
      by_cases h9 : r = ⟨9, by have := M.hregs; omega⟩
      · subst h9; simp [reg] at eq; exact hnot (eq ▸ ha)
      · simp [reg, Function.update_of_ne h9] at eq
    · intro i _ hi lk
      exact (hi (Finmap.mem_of_lookup_eq_some lk)).elim
  have hend := guard_trace tr hguard
  obtain ⟨x, hx⟩ := hne
  have hxT := hend.live hx
  change x ∈ t.heap.keys at hxT
  rw [htHeap] at hxT
  exact Finset.notMem_empty x hxT

theorem physMerger_dir_mem (M : PhysMerger) {d : Directory} {dir : ℕ} {I : Inputs}
    {loc : LocatorTable} {phi : ℕ} {owned : Rows 10}
    (hrep : M.Rep d dir I loc phi owned) : dir ∈ owned.keys := by
  by_cases hne : owned.keys.Nonempty
  · exact physMerger_dir_mem_of_nonempty M hrep hne
  · exfalso
    have hEmpty : owned = ∅ := by
      apply Finmap.ext_lookup; intro i
      exact Finmap.lookup_eq_none.mpr fun m => hne ⟨i, Finmap.mem_keys.mpr m⟩
    -- Build one non-empty merger for `I1 = ⟨[(0, 0)], []⟩`
    let p0 : Point := (0, 0)
    have hch1 : UpperChain ({p0} : Finset Point) = [p0] := by
      have hv : vertexFinset ({p0} : Finset Point) = {p0} := by
        ext q; rw [mem_vertexFinset, Finset.mem_singleton]
        constructor
        · exact fun h => Finset.mem_singleton.mp (upperVertices_subset _ h)
        · rintro rfl
          exact (upperVertex_iff_erase (Finset.mem_singleton_self p0)).mpr (by simp)
      simp [UpperChain, hv]
    have hch0 : UpperChain (∅ : Finset Point) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q hq; exact Finset.notMem_empty q (upperVertices_subset _ (mem_upperChain.mp hq))
    let I1 : Inputs := ⟨[p0], []⟩
    have hleg1 : I1.Legal := ⟨by simp [I1, hch1], by simp [I1, hch0]⟩
    let d1 : Directory := ⟨fun _ => 0, fun _ => 0, fun _ => none⟩
    let rowBase : Fin 10 → Word := ![.scalar 0, .scalar 0, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil]
    let rowPkt : Fin 10 → Word := ![.ptr 0, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil]
    let fr1 : Rows 10 := ((∅ : Rows 10).insert 0 rowBase).insert 1 rowPkt
    have hdir1 : DirStored10 d1 fr1 I1.points := by
      refine ⟨?_, ?_⟩
      · intro q hq
        have : q = p0 := by simpa [I1, Inputs.points] using hq
        subst this
        exact ⟨rowBase, by simp [fr1, d1, Finmap.lookup_insert_of_ne], rfl, rfl⟩
      · intro a ha b hb _
        have ea : a = p0 := by simpa [I1, Inputs.points] using Finset.mem_coe.mp ha
        have eb : b = p0 := by simpa [I1, Inputs.points] using Finset.mem_coe.mp hb
        exact ea.trans eb.symm
    let regC : Fin M.regs → Word :=
      Function.update (fun _ => .nil) ⟨0, by have := M.hregs; omega⟩ (.ptr 1)
    let sC : Store M.regs 10 := ⟨regC, fr1⟩
    have hpktA : Packet10 d1 fr1 (sC.reg ⟨0, by have := M.hregs; omega⟩) I1.left [1] :=
      ⟨by simp [sC, regC], rowPkt, by simp [fr1], by simp [rowPkt, d1], rfl⟩
    have hpktB : Packet10 d1 fr1 (sC.reg ⟨1, by have := M.hregs; omega⟩) I1.right [] := by
      change sC.reg ⟨1, by have := M.hregs; omega⟩ = .nil
      simp [sC, regC]
    obtain ⟨_, own2, _, dir2, loc2, phi2, _, _, _, _, _, _, _, _, _, _, hrep2, _, _⟩ :=
      M.create_runs d1 I1 sC fr1 [1] [] hleg1 rfl hdir1 hpktA hpktB
        (List.nodup_singleton 1) List.nodup_nil
    have hne2 : own2.keys.Nonempty := by
      have hp0vis : p0 ∈ I1.visible := by simp [Inputs.visible, Inputs.points, I1, hch1]
      obtain ⟨_, lk, _⟩ := M.locator_base hrep2 p0 hp0vis
      exact ⟨loc2.locate p0, Finmap.mem_of_lookup_eq_some lk⟩
    -- Run `M.reclaim` on `owned = ∅` with single-row frame `g = dir + 1` (size 1)
    let g : ℕ := dir + 1
    let frG : Rows 10 := (∅ : Rows 10).insert g (fun _ => .nil)
    have hfrGcard : frG.keys.card = 1 := by simp [frG, keys_insert_eq]
    have hdirNotFr : dir ∉ frG := by
      intro hm; rcases Finmap.mem_insert.mp hm with h | h
      · omega
      · exact Finmap.notMem_empty h
    let reg1 : Fin M.regs → Word :=
      Function.update (fun _ => .nil) ⟨9, by have := M.hregs; omega⟩ (.ptr dir)
    let s1 : Store M.regs 10 := ⟨reg1, frG⟩
    have hheap1 : s1.heap = owned ∪ frG := by rw [hEmpty]; ext i; simp [s1]
    have hdis1 : owned.Disjoint frG := by rw [hEmpty]; intro _ h _; exact (Finmap.notMem_empty h).elim
    obtain ⟨t1, _, ⟨last1, halt1, tr1⟩, _, _⟩ :=
      M.reclaim_runs d dir I loc phi s1 owned frG hrep hheap1 hdis1 (by simp [s1, reg1])
    -- Run `M.reclaim` on `own2` with empty frame
    let reg2 : Fin M.regs → Word :=
      Function.update (fun _ => .nil) ⟨9, by have := M.hregs; omega⟩ (.ptr dir2)
    let s2 : Store M.regs 10 := ⟨reg2, own2⟩
    have hheap2 : s2.heap = own2 ∪ ∅ := by ext i; simp [s2]
    have hdis2 : own2.Disjoint (∅ : Rows 10) := fun _ _ h => (Finmap.notMem_empty h).elim
    obtain ⟨t2, _, ⟨last2, halt2, tr2⟩, ht2Heap, _⟩ :=
      M.reclaim_runs d1 dir2 I1 loc2 phi2 s2 own2 ∅ hrep2 hheap2 hdis2 (by simp [s2, reg2])
    -- Any trace from `s1` with peak ≤ 1 only executes pure register instructions
    -- and maps identically onto `s2` with `own2` completely untouched!
    have sim : ∀ {a1 b1 : M.reclaim.machine.State} {k p : ℕ},
        Trace M.reclaim.machine a1 b1 k p →
        p ≤ 1 → a1.heap = frG → (∀ r x, a1.reg r = .ptr x → x = dir) →
        ∃ (b2 : M.reclaim.machine.State) (k' p' : ℕ),
          Trace M.reclaim.machine ⟨a1.pc, fun r => renPtr dir2 (a1.reg r), own2⟩ b2 k' p' ∧
          b2.pc = b1.pc ∧ b2.heap = own2 := by
      intro a1 b1 k p tr
      induction tr with
      | refl a =>
        intro _ _ _
        exact ⟨⟨a.pc, fun r => renPtr dir2 (a.reg r), own2⟩, 0, own2.keys.card, .refl _, rfl, rfl⟩
      | @step a1 a1' b1 k' p' st rest ih =>
        intro hp haHeap haReg
        have hp1 : p' ≤ 1 := (le_max_right _ _).trans hp
        rcases a1 with ⟨pc1, rg1, hp1_⟩
        dsimp only at haHeap haReg
        subst haHeap
        cases op : M.reclaim.code pc1 with
        | halt => simp [PointerMachine.step, Routine.machine, op] at st
        | alloc dst nxt =>
          simp [PointerMachine.step, Routine.machine, op] at st
          subst a1'
          have hcard := trace_start_card rest
          have hfr : frG.keys.sup Nat.succ ∉ frG.keys := fresh_notMem frG
          change (frG.insert (frG.keys.sup Nat.succ) _).keys.card ≤ p' at hcard
          rw [keys_insert_card_of_notMem _ hfr, hfrGcard] at hcard
          omega
        | read ptr fld dst nxt =>
          cases hpr : rg1 ptr with
          | nil | scalar _ => simp [PointerMachine.step, Routine.machine, op, hpr] at st
          | ptr x =>
            have hx : x = dir := haReg ptr x hpr
            have hlk : frG.lookup x = none := Finmap.lookup_eq_none.mpr (hx ▸ hdirNotFr)
            simp [PointerMachine.step, Routine.machine, op, hpr, hlk] at st
        | write ptr fld src nxt =>
          cases hpr : rg1 ptr with
          | nil | scalar _ => simp [PointerMachine.step, Routine.machine, op, hpr] at st
          | ptr x =>
            have hx : x = dir := haReg ptr x hpr
            have hlk : frG.lookup x = none := Finmap.lookup_eq_none.mpr (hx ▸ hdirNotFr)
            simp [PointerMachine.step, Routine.machine, op, hpr, hlk] at st
        | release ptr nxt =>
          cases hpr : rg1 ptr with
          | nil | scalar _ => simp [PointerMachine.step, Routine.machine, op, hpr] at st
          | ptr x =>
            have hx : x = dir := haReg ptr x hpr
            have hnotx : x ∉ frG := hx ▸ hdirNotFr
            simp [PointerMachine.step, Routine.machine, op, hpr, hnotx] at st
        | clear dst nxt =>
          simp [PointerMachine.step, Routine.machine, op] at st; subst a1'
          have hreg' : ∀ r x, Function.update rg1 dst .nil r = .ptr x → x = dir := by
            intro r x hr; by_cases eq : r = dst
            · subst eq; simp at hr
            · rw [Function.update_of_ne eq] at hr; exact haReg r x hr
          obtain ⟨b2, k2, p2, tr2', hpc2, hhp2⟩ := ih hp1 rfl hreg'
          have hupd : (fun r => renPtr dir2 (Function.update rg1 dst .nil r)) =
              Function.update (fun r => renPtr dir2 (rg1 r)) dst .nil := by
            funext r; by_cases eq : r = dst <;> simp [eq, Function.update, renPtr]
          rw [hupd] at tr2'
          have st2 : M.reclaim.machine.step ⟨pc1, fun r => renPtr dir2 (rg1 r), own2⟩ =
              some ⟨nxt, Function.update (fun r => renPtr dir2 (rg1 r)) dst .nil, own2⟩ := by
            simp [PointerMachine.step, Routine.machine, op]
          exact ⟨b2, k2 + 1, max own2.keys.card p2, Trace.step st2 tr2', hpc2, hhp2⟩
        | constant v dst nxt =>
          simp [PointerMachine.step, Routine.machine, op] at st; subst a1'
          have hreg' : ∀ r x, Function.update rg1 dst (.scalar v) r = .ptr x → x = dir := by
            intro r x hr; by_cases eq : r = dst
            · subst eq; simp at hr
            · rw [Function.update_of_ne eq] at hr; exact haReg r x hr
          obtain ⟨b2, k2, p2, tr2', hpc2, hhp2⟩ := ih hp1 rfl hreg'
          have hupd : (fun r => renPtr dir2 (Function.update rg1 dst (.scalar v) r)) =
              Function.update (fun r => renPtr dir2 (rg1 r)) dst (.scalar v) := by
            funext r; by_cases eq : r = dst <;> simp [eq, Function.update, renPtr]
          rw [hupd] at tr2'
          have st2 : M.reclaim.machine.step ⟨pc1, fun r => renPtr dir2 (rg1 r), own2⟩ =
              some ⟨nxt, Function.update (fun r => renPtr dir2 (rg1 r)) dst (.scalar v), own2⟩ := by
            simp [PointerMachine.step, Routine.machine, op]
          exact ⟨b2, k2 + 1, max own2.keys.card p2, Trace.step st2 tr2', hpc2, hhp2⟩
        | copy src dst nxt =>
          simp [PointerMachine.step, Routine.machine, op] at st; subst a1'
          have hreg' : ∀ r x, Function.update rg1 dst (rg1 src) r = .ptr x → x = dir := by
            intro r x hr; by_cases eq : r = dst
            · subst eq; simp at hr; exact haReg src x hr
            · rw [Function.update_of_ne eq] at hr; exact haReg r x hr
          obtain ⟨b2, k2, p2, tr2', hpc2, hhp2⟩ := ih hp1 rfl hreg'
          have hupd : (fun r => renPtr dir2 (Function.update rg1 dst (rg1 src) r)) =
              Function.update (fun r => renPtr dir2 (rg1 r)) dst (renPtr dir2 (rg1 src)) := by
            funext r; by_cases eq : r = dst <;> simp [eq, Function.update]
          rw [hupd] at tr2'
          have st2 : M.reclaim.machine.step ⟨pc1, fun r => renPtr dir2 (rg1 r), own2⟩ =
              some ⟨nxt, Function.update (fun r => renPtr dir2 (rg1 r)) dst (renPtr dir2 (rg1 src)), own2⟩ := by
            simp [PointerMachine.step, Routine.machine, op]
          exact ⟨b2, k2 + 1, max own2.keys.card p2, Trace.step st2 tr2', hpc2, hhp2⟩
        | arithmetic ar x y dst nxt =>
          cases hx : rg1 x <;> cases hy : rg1 y <;> simp [PointerMachine.step, Routine.machine, op, hx, hy] at st
          rename_i vx vy
          subst a1'
          have hreg' : ∀ r z, Function.update rg1 dst (.scalar (ar.eval vx vy)) r = .ptr z → z = dir := by
            intro r z hr; by_cases eq : r = dst
            · subst eq; simp at hr
            · rw [Function.update_of_ne eq] at hr; exact haReg r z hr
          obtain ⟨b2, k2, p2, tr2', hpc2, hhp2⟩ := ih hp1 rfl hreg'
          have hupd : (fun r => renPtr dir2 (Function.update rg1 dst (.scalar (ar.eval vx vy)) r)) =
              Function.update (fun r => renPtr dir2 (rg1 r)) dst (.scalar (ar.eval vx vy)) := by
            funext r; by_cases eq : r = dst <;> simp [eq, Function.update, renPtr]
          rw [hupd] at tr2'
          have st2 : M.reclaim.machine.step ⟨pc1, fun r => renPtr dir2 (rg1 r), own2⟩ =
              some ⟨nxt, Function.update (fun r => renPtr dir2 (rg1 r)) dst (.scalar (ar.eval vx vy)), own2⟩ := by
            simp [PointerMachine.step, Routine.machine, op, hx, hy, renPtr]
          exact ⟨b2, k2 + 1, max own2.keys.card p2, Trace.step st2 tr2', hpc2, hhp2⟩
        | equal x y yes no =>
          simp [PointerMachine.step, Routine.machine, op] at st; subst a1'
          have heqIff : renPtr dir2 (rg1 x) = renPtr dir2 (rg1 y) ↔ rg1 x = rg1 y := by
            cases hx : rg1 x <;> cases hy : rg1 y <;> simp [renPtr]
            rename_i a b
            exact (haReg x a hx).trans (haReg y b hy).symm
          obtain ⟨b2, k2, p2, tr2', hpc2, hhp2⟩ := ih hp1 rfl haReg
          have st2 : M.reclaim.machine.step ⟨pc1, fun r => renPtr dir2 (rg1 r), own2⟩ =
              some ⟨if rg1 x = rg1 y then yes else no, fun r => renPtr dir2 (rg1 r), own2⟩ := by
            simp [PointerMachine.step, Routine.machine, op, heqIff]
          exact ⟨b2, k2 + 1, max own2.keys.card p2, Trace.step st2 tr2', hpc2, hhp2⟩
        | less x y yes no =>
          cases hx : rg1 x <;> cases hy : rg1 y <;> simp [PointerMachine.step, Routine.machine, op, hx, hy] at st
          rename_i vx vy
          subst a1'
          obtain ⟨b2, k2, p2, tr2', hpc2, hhp2⟩ := ih hp1 rfl haReg
          have st2 : M.reclaim.machine.step ⟨pc1, fun r => renPtr dir2 (rg1 r), own2⟩ =
              some ⟨if vx < vy then yes else no, fun r => renPtr dir2 (rg1 r), own2⟩ := by
            simp [PointerMachine.step, Routine.machine, op, hx, hy, renPtr]
          exact ⟨b2, k2 + 1, max own2.keys.card p2, Trace.step st2 tr2', hpc2, hhp2⟩
      | weaken _ _ hp' ih =>
        intro hp haHeap haReg
        exact ih (hp'.trans hp) haHeap haReg
    have hreg1Init : ∀ r x, (M.reclaim.state M.reclaim.first s1).reg r = .ptr x → x = dir := by
      intro (r : Fin M.regs) x hr
      change reg1 r = .ptr x at hr
      by_cases h9 : r = ⟨9, by have := M.hregs; omega⟩
      · subst h9; simp [reg1] at hr; exact hr.symm
      · simp [reg1, Function.update_of_ne h9] at hr
    have hs1size : s1.size ≤ 1 := by simp [Store.size, s1, hfrGcard]
    obtain ⟨b2, k2, p2, tr2sim, hpc2, hhp2⟩ := sim tr1 hs1size rfl hreg1Init
    have hregEq : (fun r => renPtr dir2 ((M.reclaim.state M.reclaim.first s1).reg r)) =
        (M.reclaim.state M.reclaim.first s2).reg := by
      funext (r : Fin M.regs)
      change renPtr dir2 (reg1 r) = reg2 r
      by_cases h9 : r = ⟨9, by have := M.hregs; omega⟩
      · subst h9; simp [reg1, reg2, renPtr]
      · simp [reg1, reg2, Function.update_of_ne h9, renPtr]
    rw [hregEq] at tr2sim
    have hst1 : M.reclaim.machine.step b2 = none := by
      cases b2; dsimp only at hpc2; simp [PointerMachine.step, Routine.machine, hpc2, Routine.state, halt1]
    have hst2 : M.reclaim.machine.step (M.reclaim.state last2 t2) = none := by
      simp [PointerMachine.step, Routine.machine, Routine.state, halt2]
    have heqB := trace_det tr2sim tr2 hst1 hst2
    have hheapEq : own2 = ∅ := by
      have := congrArg PointerMachine.State.heap heqB
      rw [hhp2] at this
      exact this.trans ht2Heap
    obtain ⟨x, hx⟩ := hne2
    rw [hheapEq] at hx
    exact Finset.notMem_empty x hx

def optPtr : Option ℕ → Word
  | none => .nil
  | some a => .ptr a

def mkRow (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : Word) : Fin 10 → Word :=
  ![f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]

/-- Block header row at `root`:
`0`: rootChainHead, `1`: treeRoot, `2`: baseListHead, `3`: baseListTail. -/
def headerRow (rcHead : Option ℕ) (treeRoot blHead blTail : ℕ) : Fin 10 → Word :=
  mkRow (optPtr rcHead) (.ptr treeRoot) (.ptr blHead) (.ptr blTail) .nil .nil .nil .nil .nil .nil

/-- Internal base descriptor row (`intBase = handle p`):
`0`: p.1, `1`: p.2, `2`: extBase (d.base p if live, nil if dead),
`3`: deadFlag (nil if live, scalar 1 if dead),
`4`: rootVisFlag (scalar 1 if visible at root, nil otherwise),
`5`: rootCell (ptr in rootChain if visible at root, nil otherwise),
`6`: leafPtr (owning leaf in tree, nil if physically removed),
`7`: leafCell (cell in owning leaf DLL, nil if physically removed),
`8`: locTop (top LocEntry on merger-locator stack, nil if not visible at any fork),
`9`: nextBase (next in historical baseList). -/
def baseRow (p : Point) (extBase : Option ℕ) (live rootVis : Bool)
    (rootCell leafPtr leafCell locTop nextBase : Option ℕ) : Fin 10 → Word :=
  mkRow
    (.scalar p.1)
    (.scalar p.2)
    (optPtr extBase)
    (if live then .nil else .scalar 1)
    (if rootVis then .scalar 1 else .nil)
    (optPtr rootCell)
    (optPtr leafPtr)
    (optPtr leafCell)
    (optPtr locTop)
    (optPtr nextBase)

/-- Root upper-chain DLL cell (`0`: d.base p, `1`: next, `2`: prev, `3`: intBase). -/
def rootCellRow (extBase : ℕ) (next prev : Option ℕ) (intBase : ℕ) : Fin 10 → Word :=
  mkRow (.ptr extBase) (optPtr next) (optPtr prev) (.ptr intBase) .nil .nil .nil .nil .nil .nil

/-- Leaf tree node (`0`: tag=0, `1`: hullLen, `2`: chainHead). -/
def leafNodeRow (hullLen : ℕ) (chainHead : Option ℕ) : Fin 10 → Word :=
  mkRow (.scalar 0) (.scalar hullLen) (optPtr chainHead) .nil .nil .nil .nil .nil .nil .nil

/-- Fork tree node (`0`: tag=1 ordinary / 2 proper, `1`: hullLen, `2`: chainHead,
`3`: left, `4`: right, `5`: mergerDir). -/
def forkNodeRow (isProper : Bool) (hullLen : ℕ) (chainHead : Option ℕ)
    (left right dir : ℕ) : Fin 10 → Word :=
  mkRow (.scalar (if isProper then 2 else 1)) (.scalar hullLen) (optPtr chainHead)
    (.ptr left) (.ptr right) (.ptr dir) .nil .nil .nil .nil

/-- Leaf chain DLL cell (`0`: intBase, `1`: next, `2`: prev). -/
def leafCellRow (intBase : ℕ) (next prev : Option ℕ) : Fin 10 → Word :=
  mkRow (.ptr intBase) (optPtr next) (optPtr prev) .nil .nil .nil .nil .nil .nil .nil

/-- Fork chain / merger-locator stack entry:
`0`: intBase, `1`: chainNext, `2`: chainPrev, `3`: mergerLoc, `4`: ownerFork,
`5`: side (0=left, 1=right), `6`: stackBelow, `7`: stackAbove. -/
def locEntryRow (intBase : ℕ) (cNext cPrev : Option ℕ) (mergerLoc ownerFork : ℕ)
    (side : Bool) (sBelow sAbove : Option ℕ) : Fin 10 → Word :=
  mkRow (.ptr intBase) (optPtr cNext) (optPtr cPrev) (.ptr mergerLoc) (.ptr ownerFork)
    (.scalar (if side then 1 else 0)) (optPtr sBelow) (optPtr sAbove) .nil .nil

/-! ### Doubly-linked list representation helpers -/

/-- Generic doubly-linked list along fields `1` (next) and `2` (prev), where `mkRowFn`
builds each cell row from `(item, nextOpt, prevOpt)`. -/
def DLL {α : Type} (mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word)
    (h : Rows 10) : Option ℕ → Option ℕ → List (ℕ × α) → Prop
  | _, headOpt, [] => headOpt = none ∧ h = ∅
  | prevOpt, headOpt, (a, x) :: rest =>
      headOpt = some a ∧
      ∃ restH : Rows 10,
        a ∉ restH ∧
        h = restH.insert a (mkRowFn x (rest.head?.map Prod.fst) prevOpt) ∧
        DLL mkRowFn restH (some a) (rest.head?.map Prod.fst) rest

theorem DLL.keys_eq {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    {h : Rows 10} {prevOpt headOpt : Option ℕ} {xs : List (ℕ × α)}
    (hd : DLL mkRowFn h prevOpt headOpt xs) :
    h.keys = (xs.map Prod.fst).toFinset ∧ (xs.map Prod.fst).Nodup := by
  induction xs generalizing h prevOpt headOpt with
  | nil =>
    obtain ⟨_, rfl⟩ := hd
    exact ⟨by simp, List.nodup_nil⟩
  | cons ax rest ih =>
    obtain ⟨a, x⟩ := ax
    obtain ⟨_, restH, hnot, rfl, hrest⟩ := hd
    obtain ⟨hk, hnd⟩ := ih hrest
    refine ⟨by rw [keys_insert_eq, hk]; simp, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
    intro hm
    exact hnot (Finmap.mem_keys.mp (hk ▸ List.mem_toFinset.mpr hm))

theorem DLL.card_eq {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    {h : Rows 10} {prevOpt headOpt : Option ℕ} {xs : List (ℕ × α)}
    (hd : DLL mkRowFn h prevOpt headOpt xs) :
    h.keys.card = xs.length := by
  obtain ⟨hk, hnd⟩ := hd.keys_eq
  rw [hk, List.toFinset_card_of_nodup hnd, List.length_map]

theorem DLL.to_spine {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    (hnext : ∀ x n p, mkRowFn x n p 1 = optPtr n)
    {h : Rows 10} {prevOpt headOpt : Option ℕ} {xs : List (ℕ × α)}
    (hd : DLL mkRowFn h prevOpt headOpt xs) :
    Spine 1 h (optPtr headOpt) (xs.map Prod.fst) := by
  induction xs generalizing h prevOpt headOpt with
  | nil =>
    obtain ⟨rfl, _⟩ := hd; rfl
  | cons ax rest ih =>
    obtain ⟨a, x⟩ := ax
    obtain ⟨rfl, restH, hnot, rfl, hrest⟩ := hd
    refine ⟨rfl, mkRowFn x (rest.head?.map Prod.fst) prevOpt, Finmap.lookup_insert _, ?_⟩
    rw [hnext]
    apply (ih hrest).mono
    intro b hb
    have hne : b ≠ a := fun eq => by
      subst eq
      obtain ⟨hk, _⟩ := hrest.keys_eq
      exact hnot (Finmap.mem_keys.mp (hk ▸ List.mem_toFinset.mpr hb))
    exact Finmap.lookup_insert_of_ne _ hne

theorem DLL.to_packet10 {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    {d : Directory} {pt : α → Point}
    (h0 : ∀ x n p, mkRowFn x n p 0 = .ptr (d.base (pt x)))
    (h1 : ∀ x n p, mkRowFn x n p 1 = optPtr n)
    {h : Rows 10} {prevOpt headOpt : Option ℕ} {xs : List (ℕ × α)}
    (hd : DLL mkRowFn h prevOpt headOpt xs) :
    Packet10 d h (optPtr headOpt) (xs.map (fun ax => pt ax.2)) (xs.map Prod.fst) := by
  induction xs generalizing h prevOpt headOpt with
  | nil =>
    obtain ⟨rfl, _⟩ := hd; rfl
  | cons ax rest ih =>
    obtain ⟨a, x⟩ := ax
    obtain ⟨rfl, restH, hnot, rfl, hrest⟩ := hd
    refine ⟨rfl, mkRowFn x (rest.head?.map Prod.fst) prevOpt, Finmap.lookup_insert _, h0 _ _ _, ?_⟩
    rw [h1]
    have htail := ih hrest
    -- Lift Packet10 across insert of `a ∉ restH`
    have lift : ∀ {ps : List Point} {as_ : List ℕ} {w : Word},
        Packet10 d restH w ps as_ → (∀ b ∈ as_, b ≠ a) →
        Packet10 d (restH.insert a (mkRowFn x (rest.head?.map Prod.fst) prevOpt)) w ps as_ := by
      intro ps
      induction ps with
      | nil => intro as_ w hp _; cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
      | cons q qs ihp =>
        intro as_ w hp hne
        cases as_ with
        | nil => exact hp.elim
        | cons b bs =>
          obtain ⟨rfl, row, lk, r0, tail⟩ := hp
          exact ⟨rfl, row, (Finmap.lookup_insert_of_ne _ (hne b (.head _))).trans lk, r0,
            ihp tail (fun c hc => hne c (.tail _ hc))⟩
    apply lift htail
    intro b hb heq
    subst heq
    obtain ⟨hk, _⟩ := hrest.keys_eq
    exact hnot (Finmap.mem_keys.mp (hk ▸ List.mem_toFinset.mpr hb))

theorem DLL.lookup_mem {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    {h : Rows 10} {prevOpt headOpt : Option ℕ} {xs : List (ℕ × α)}
    (hd : DLL mkRowFn h prevOpt headOpt xs) {i : ℕ} {row : Fin 10 → Word}
    (hl : h.lookup i = some row) :
    ∃ x n p, (i, x) ∈ xs ∧ row = mkRowFn x n p ∧
      (∀ a, n = some a → a ∈ h.keys) ∧
      (∀ a, p = some a → a ∈ h.keys ∨ p = prevOpt) := by
  induction xs generalizing h prevOpt headOpt with
  | nil =>
    obtain ⟨_, rfl⟩ := hd; simp at hl
  | cons ax rest ih =>
    obtain ⟨a, x⟩ := ax
    obtain ⟨_, restH, hnot, rfl, hrest⟩ := hd
    by_cases eq : i = a
    · subst eq
      rw [Finmap.lookup_insert] at hl
      obtain rfl := Option.some.inj hl
      refine ⟨x, rest.head?.map Prod.fst, prevOpt, .head _, rfl, ?_, fun _ _ => .inr rfl⟩
      intro b hb
      cases rest with
      | nil => simp at hb
      | cons by_ bs =>
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hb
        subst hb
        obtain ⟨hk, _⟩ := hrest.keys_eq
        rw [keys_insert_eq]; exact Finset.mem_insert_of_mem (hk ▸ List.mem_toFinset.mpr (.head _))
    · rw [Finmap.lookup_insert_of_ne _ eq] at hl
      obtain ⟨y, n, p, hmem, rfl, hn, hp⟩ := ih hrest hl
      refine ⟨y, n, p, .tail _ hmem, rfl,
        fun b hb => by rw [keys_insert_eq]; exact Finset.mem_insert_of_mem (hn b hb),
        fun b hb => ?_⟩
      rcases hp b hb with hbk | hpeq
      · exact .inl (by rw [keys_insert_eq]; exact Finset.mem_insert_of_mem hbk)
      · rw [hpeq] at hb
        obtain rfl := Option.some.inj hb
        exact .inl (by rw [keys_insert_eq]; exact Finset.mem_insert_self a _)

/-! ### Tree Heap Representation (`TreeRep`) -/

/-- Recursive physical representation of a `TNode M` subtree in `treeHeap`.
Tracks:
- `rootNode`: heap address of the root node row
- `above`: parent `LocEntry` address above `t` on each `intBase`'s stack (`none` outside visible vertices)
- `topIn`: top `LocEntry` address *within* `t` for each `intBase` (`none` for a leaf or hidden-in-leaf)
- `leafMap`: `(leafNode, leafCell)` pair for each `intBase ∈ t.addrs`
- `chainHead`: head of `rootNode`'s upper-chain DLL. -/
inductive TreeRep (M : PhysMerger) :
    Form → TNode M → ℕ → (ℕ → Option ℕ) → (ℕ → Option ℕ) →
    (ℕ → Option (ℕ × ℕ)) → Option ℕ → Rows 10 → Prop where
  | leaf (xs : List Elem) (cells : List (ℕ × Elem)) (leafNode : ℕ)
      (above : ℕ → Option ℕ) (headOpt : Option ℕ) (cellRows : Rows 10)
      (hMatch : cells.map Prod.snd = xs)
      (hDll : DLL (fun e n p => leafCellRow e.1 n p) cellRows none headOpt cells)
      (hNotIn : leafNode ∉ cellRows)
      (hAbove : ∀ b, above b ≠ none → ∃ q ∈ vertexFinset (TNode.leaf (M := M) xs).pts,
        (TNode.leaf (M := M) xs).handleOf q = b) :
      TreeRep M .leaf (.leaf xs) leafNode above
        (fun _ => none)
        (fun b => (cells.find? (fun ce => ce.2.1 == b)).map (fun ce => (leafNode, ce.1)))
        headOpt
        (cellRows.insert leafNode (leafNodeRow xs.length headOpt))
  | fork (isProper : Bool) (fl fr : Form) (l r : TNode M)
      (dir : ℕ) (loc : LocatorTable) (phiM : ℕ) (ownM : Rows 10)
      (forkNode lNode rNode : ℕ)
      (above topL topR : ℕ → Option ℕ)
      (leafL leafR : ℕ → Option (ℕ × ℕ))
      (headL headR headOpt : Option ℕ)
      (leftHeap rightHeap entryRows : Rows 10)
      (entries : List (ℕ × Point))
      (hEntries : entries.map Prod.snd = UpperChain (l.pts ∪ r.pts))
      (hDll : DLL (fun q n p =>
        let b := (TNode.fork l r dir loc phiM ownM).handleOf q
        let side := decide (q ∈ vertexFinset r.pts)
        let below := if side then topR b else topL b
        locEntryRow b n p (loc.locate q) forkNode side below (above b))
        entryRows none headOpt entries)
      (hEntryAddr : ∀ q ∈ UpperChain (l.pts ∪ r.pts),
        ∃ a, (a, q) ∈ entries)
      (hLeft : TreeRep M fl l lNode
        (fun b => if b ∈ l.addrs then
          (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b)).map Prod.fst
         else none)
        topL leafL headL leftHeap)
      (hRight : TreeRep M fr r rNode
        (fun b => if b ∈ r.addrs then
          (entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b)).map Prod.fst
         else none)
        topR leafR headR rightHeap)
      (hDisLR : leftHeap.Disjoint rightHeap)
      (hDisML : ownM.Disjoint leftHeap) (hDisMR : ownM.Disjoint rightHeap)
      (hDisEL : entryRows.Disjoint leftHeap) (hDisER : entryRows.Disjoint rightHeap)
      (hDisEM : entryRows.Disjoint ownM)
      (hNotIn : forkNode ∉ (entryRows ∪ ownM ∪ leftHeap ∪ rightHeap))
      (hAbove : ∀ b, above b ≠ none → ∃ q ∈ vertexFinset (l.pts ∪ r.pts),
        (TNode.fork l r dir loc phiM ownM).handleOf q = b) :
      TreeRep M (.branch isProper fl fr) (.fork l r dir loc phiM ownM) forkNode above
        (fun b =>
          match entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b) with
          | some eq_ => some eq_.1
          | none => if b ∈ l.addrs then topL b else topR b)
        (fun b => if b ∈ l.addrs then leafL b else leafR b)
        headOpt
        ((entryRows ∪ ownM ∪ leftHeap ∪ rightHeap).insert forkNode
          (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt lNode rNode dir))

theorem TreeRep.root_mem {M : PhysMerger} {f : Form} {t : TNode M} {rNode : ℕ}
    {above topIn leafMap headOpt th}
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th) :
    rNode ∈ th.keys := by
  cases hr <;> rw [keys_insert_eq] <;> exact Finset.mem_insert_self ..

/-- Exact heap size of `treeHeap`: equals `t.nodes + t.entries + t.mergerSpace`! -/
theorem TreeRep.card_eq {M : PhysMerger} {f : Form} {t : TNode M} {rNode : ℕ}
    {above topIn leafMap headOpt th}
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th) :
    th.keys.card = t.nodes + t.entries + t.mergerSpace := by
  induction hr with
  | leaf xs cells leafNode _ headOpt cellRows hMatch hDll hNotIn _ =>
    rw [keys_insert_card_of_notMem _ (fun m => hNotIn (Finmap.mem_keys.mp m)), hDll.card_eq]
    have hlen : cells.length = xs.length := by simpa using congrArg List.length hMatch
    simp [TNode.nodes, TNode.entries, TNode.mergerSpace, hlen]; omega
  | fork isProper fl fr l r dir loc phiM ownM forkNode lNode rNode _ _ _ _ _ _ _ headOpt
      leftHeap rightHeap entryRows entries hEntries hDll _ _ _ hDisLR hDisML hDisMR
      hDisEL hDisER hDisEM hNotIn _ ihL ihR =>
    rw [keys_insert_card_of_notMem _ (fun m => hNotIn (Finmap.mem_keys.mp m))]
    have d1 : (entryRows ∪ ownM ∪ leftHeap).Disjoint rightHeap :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hDisER, hDisMR⟩, hDisLR⟩
    have d2 : (entryRows ∪ ownM).Disjoint leftHeap :=
      rows_disjoint_union_left.mpr ⟨hDisEL, hDisML⟩
    rw [rows_union_card d1, rows_union_card d2, rows_union_card hDisEM, hDll.card_eq, ihL, ihR]
    have hlen : entries.length = (vertexFinset (l.pts ∪ r.pts)).card := by
      have := congrArg List.length hEntries
      simp only [List.length_map, chain_length] at this
      exact this
    simp only [TNode.nodes, TNode.entries, TNode.mergerSpace]
    omega

/-- Top entry within `t` (when `some a`) always lives inside `treeHeap.keys`. -/
theorem TreeRep.topIn_mem {M : PhysMerger} {f : Form} {t : TNode M} {rNode : ℕ}
    {above topIn leafMap headOpt th}
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th) :
    ∀ b a, topIn b = some a → a ∈ th.keys := by
  induction hr with
  | leaf => intro _ _ h; cases h
  | fork isProper fl fr l r dir loc phiM ownM forkNode lNode rNode _ topL topR _ _ _ _ _
      leftHeap rightHeap entryRows entries _ hDll _ _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    intro b a ha
    rw [keys_insert_eq]
    apply Finset.mem_insert_of_mem
    simp only [Finmap.keys_union, Finset.mem_union]
    dsimp only at ha
    cases hfind : entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b) with
    | some eq_ =>
      rw [hfind] at ha
      obtain rfl := Option.some.inj ha
      have hmem := List.mem_of_find?_eq_some hfind
      exact .inl (.inl (.inl (hDll.keys_eq.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmem))))
    | none =>
      rw [hfind] at ha
      split_ifs at ha with hbl
      · exact .inl (.inr (ihL b a ha))
      · exact .inr (ihR b a ha)

/-- Leaf pair `(leafNode, leafCell)` (when `some (ln, lc)`) lives inside `treeHeap.keys`. -/
theorem TreeRep.leafMap_mem {M : PhysMerger} {f : Form} {t : TNode M} {rNode : ℕ}
    {above topIn leafMap headOpt th}
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th) :
    ∀ b ln lc, leafMap b = some (ln, lc) → ln ∈ th.keys ∧ lc ∈ th.keys := by
  induction hr with
  | leaf xs cells leafNode _ _ cellRows _ hDll _ _ =>
    intro b ln lc h
    dsimp only at h
    cases hfind : cells.find? (fun ce => ce.2.1 == b) with
    | none => simp [hfind] at h
    | some ce =>
      simp only [hfind, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hmem := List.mem_of_find?_eq_some hfind
      rw [keys_insert_eq]
      exact ⟨Finset.mem_insert_self ..,
        Finset.mem_insert_of_mem (hDll.keys_eq.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmem))⟩
  | fork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    intro b ln lc h
    dsimp only at h
    rw [keys_insert_eq]
    split_ifs at h with hbl
    · obtain ⟨h1, h2⟩ := ihL b ln lc h
      exact ⟨Finset.mem_insert_of_mem (by simp [Finmap.keys_union, h1]),
        Finset.mem_insert_of_mem (by simp [Finmap.keys_union, h2])⟩
    · obtain ⟨h1, h2⟩ := ihR b ln lc h
      exact ⟨Finset.mem_insert_of_mem (by simp [Finmap.keys_union, h1]),
        Finset.mem_insert_of_mem (by simp [Finmap.keys_union, h2])⟩

/-- Pointer closure of `treeHeap`: every pointer in `treeHeap` points either inside
`treeHeap`, to an `above` entry, or to an internal base address `b ∈ t.addrs`. -/
theorem TreeRep.closed_ptrs {M : PhysMerger} {f : Form} {t : TNode M} {rNode : ℕ}
    {above topIn leafMap headOpt th}
    (hv : t.Valid M)
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th) :
    ∀ i row, th.lookup i = some row → ∀ k : Fin 10, ∀ addr, row k = .ptr addr →
      addr ∈ th.keys ∨ addr ∈ t.addrs ∨ ∃ b, above b = some addr := by
  induction hr with
  | leaf xs cells leafNode above headOpt cellRows hMatch hDll hNotIn _ =>
    intro i row lk k addr hptr
    by_cases eq : i = leafNode
    · subst eq
      rw [Finmap.lookup_insert] at lk
      obtain rfl := Option.some.inj lk
      fin_cases k <;> simp [leafNodeRow, mkRow] at hptr
      cases headOpt with
      | none => simp [optPtr] at hptr
      | some hd =>
        simp [optPtr] at hptr; subst hptr
        cases cells with
        | nil => obtain ⟨hnone, _⟩ := hDll; cases hnone
        | cons c cs =>
          obtain ⟨hsome, restH, _, rfl, _⟩ := hDll
          obtain rfl := Option.some.inj hsome
          left; rw [keys_insert_eq, keys_insert_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    · rw [Finmap.lookup_insert_of_ne _ eq] at lk
      obtain ⟨e, n, p, hmem, rfl, hn, hp⟩ := hDll.lookup_mem lk
      fin_cases k <;> simp [leafCellRow, mkRow] at hptr
      · subst hptr
        right; left
        have heXs : e ∈ xs := hMatch ▸ List.mem_map_of_mem hmem
        exact mem_image_of_mem Prod.fst (List.mem_toFinset.mpr heXs)
      · cases n with
        | none => simp [optPtr] at hptr
        | some a =>
          simp [optPtr] at hptr; subst hptr
          left; rw [keys_insert_eq]; exact Finset.mem_insert_of_mem (hn a rfl)
      · cases p with
        | none => simp [optPtr] at hptr
        | some a =>
          simp [optPtr] at hptr; subst hptr
          rcases hp a rfl with hmemK | hnone
          · left; rw [keys_insert_eq]; exact Finset.mem_insert_of_mem hmemK
          · cases hnone
  | fork isProper fl fr l r dir loc phiM ownM forkNode lNode rNode above topL topR leafL leafR
      headL headR headOpt leftHeap rightHeap entryRows entries hEntries hDll _ hLeft hRight
      hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn _ ihL ihR =>
    obtain ⟨hlv, hrv, _, _, hrepM⟩ := hv
    let fRow := forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt lNode rNode dir
    have hmem_of_entry : ∀ a ∈ entryRows.keys, a ∈ ((entryRows ∪ ownM ∪ leftHeap ∪ rightHeap).insert forkNode fRow).keys :=
      fun a ha => by rw [keys_insert_eq]; exact Finset.mem_insert_of_mem (by simp [Finmap.keys_union, ha])
    have hmem_of_ownM : ∀ a ∈ ownM.keys, a ∈ ((entryRows ∪ ownM ∪ leftHeap ∪ rightHeap).insert forkNode fRow).keys :=
      fun a ha => by rw [keys_insert_eq]; exact Finset.mem_insert_of_mem (by simp [Finmap.keys_union, ha])
    have hmem_of_left : ∀ a ∈ leftHeap.keys, a ∈ ((entryRows ∪ ownM ∪ leftHeap ∪ rightHeap).insert forkNode fRow).keys :=
      fun a ha => by rw [keys_insert_eq]; exact Finset.mem_insert_of_mem (by simp [Finmap.keys_union, ha])
    have hmem_of_right : ∀ a ∈ rightHeap.keys, a ∈ ((entryRows ∪ ownM ∪ leftHeap ∪ rightHeap).insert forkNode fRow).keys :=
      fun a ha => by rw [keys_insert_eq]; exact Finset.mem_insert_of_mem (by simp [Finmap.keys_union, ha])
    intro i row lk k addr hptr
    by_cases eq : i = forkNode
    · subst eq
      rw [Finmap.lookup_insert] at lk
      obtain rfl := Option.some.inj lk
      fin_cases k <;> simp [forkNodeRow, mkRow] at hptr
      · cases headOpt with
        | none => simp [optPtr] at hptr
        | some hd =>
          simp [optPtr] at hptr; subst hptr
          cases entries with
          | nil => obtain ⟨hnone, _⟩ := hDll; cases hnone
          | cons c cs =>
            obtain ⟨hsome, _, _, rfl, _⟩ := hDll
            obtain rfl := Option.some.inj hsome
            exact .inl (hmem_of_entry _ (by rw [keys_insert_eq]; exact Finset.mem_insert_self ..))
      · subst hptr; exact .inl (hmem_of_left _ hLeft.root_mem)
      · subst hptr; exact .inl (hmem_of_right _ hRight.root_mem)
      · subst hptr; exact .inl (hmem_of_ownM _ (physMerger_dir_mem M hrepM))
    · rw [Finmap.lookup_insert_of_ne _ eq] at lk
      by_cases hiE : i ∈ entryRows
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hiE)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hiE)),
          Finmap.lookup_union_left hiE] at lk
        obtain ⟨q, n, p, hmem, rfl, hn, hp⟩ := hDll.lookup_mem lk
        have hqU : q ∈ UpperChain (l.pts ∪ r.pts) := hEntries ▸ List.mem_map_of_mem hmem
        fin_cases k <;> simp [locEntryRow, mkRow] at hptr
        · subst hptr
          right; left
          exact mem_image_of_mem Prod.fst (TNode.handleOf_mem (t := TNode.fork l r dir loc phiM ownM)
            (by rw [TNode.pts_fork]; exact upperVertices_subset _ (mem_upperChain.mp hqU)))
        · cases n with
          | none => simp [optPtr] at hptr
          | some a => simp [optPtr] at hptr; subst hptr; exact .inl (hmem_of_entry a (hn a rfl))
        · cases p with
          | none => simp [optPtr] at hptr
          | some a =>
            simp [optPtr] at hptr; subst hptr
            rcases hp a rfl with hmk | hnone
            · exact .inl (hmem_of_entry a hmk)
            · cases hnone
        · subst hptr
          obtain ⟨_, lkm, _⟩ := M.locator_base hrepM q (by simpa [inputsAt_visible] using hqU)
          exact .inl (hmem_of_ownM _ (Finmap.mem_of_lookup_eq_some lkm))
        · subst hptr
          exact .inl (by rw [keys_insert_eq]; exact Finset.mem_insert_self ..)
        · split_ifs at hptr with hside
          · cases htr : topR ((TNode.fork l r dir loc phiM ownM).handleOf q) with
            | none => simp [htr, optPtr] at hptr
            | some a =>
              simp [htr, optPtr] at hptr; subst hptr
              exact .inl (hmem_of_right a (hRight.topIn_mem _ a htr))
          · cases htl : topL ((TNode.fork l r dir loc phiM ownM).handleOf q) with
            | none => simp [htl, optPtr] at hptr
            | some a =>
              simp [htl, optPtr] at hptr; subst hptr
              exact .inl (hmem_of_left a (hLeft.topIn_mem _ a htl))
        · cases hab : above ((TNode.fork l r dir loc phiM ownM).handleOf q) with
          | none => simp [hab, optPtr] at hptr
          | some a =>
            simp [hab, optPtr] at hptr; subst hptr
            exact .inr (.inr ⟨_, hab⟩)
      · by_cases hiM : i ∈ ownM
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hiM)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hiM)),
            Finmap.lookup_union_right hiE] at lk
          rcases M.closed_ptrs hrepM i row lk k addr hptr with hinM | ⟨q, hqI, rfl⟩
          · exact .inl (hmem_of_ownM addr hinM)
          · right; left
            simp only [TNode.addrs_fork, Finset.mem_union]
            simp only [TNode.forkDir]
            by_cases hql : q ∈ vertexFinset l.pts
            · simp only [hql, ↓reduceIte]
              exact .inl (mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hql))))
            · simp only [hql, ↓reduceIte]
              have hqr : q ∈ vertexFinset r.pts := by
                simp only [Inputs.points, inputsAt, Bool.false_eq_true, ↓reduceIte,
                  upperChain_toFinset, Finset.mem_union] at hqI
                exact hqI.resolve_left hql
              exact .inr (mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqr))))
        · by_cases hiL : i ∈ leftHeap
          · have hnEM : i ∉ entryRows ∪ ownM := fun m => (Finmap.mem_union.mp m).elim hiE hiM
            rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hiL)),
              Finmap.lookup_union_right hnEM] at lk
            rcases ihL hlv i row lk k addr hptr with hinL | hinA | ⟨b, hb⟩
            · exact .inl (hmem_of_left addr hinL)
            · exact .inr (.inl (by rw [TNode.addrs_fork]; exact Finset.mem_union_left _ hinA))
            · dsimp only at hb; split_ifs at hb with hbl
              · cases hfind : entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b) with
                | none => simp [hfind] at hb
                | some eq_ =>
                  simp only [hfind, Option.map_some, Option.some.injEq] at hb; subst hb
                  have hmem := List.mem_of_find?_eq_some hfind
                  exact .inl (hmem_of_entry _ (hDll.keys_eq.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmem)))
          · have hnEML : i ∉ entryRows ∪ ownM ∪ leftHeap := fun m =>
              (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hiE hiM) hiL
            rw [Finmap.lookup_union_right hnEML] at lk
            rcases ihR hrv i row lk k addr hptr with hinR | hinA | ⟨b, hb⟩
            · exact .inl (hmem_of_right addr hinR)
            · exact .inr (.inl (by rw [TNode.addrs_fork]; exact Finset.mem_union_right _ hinA))
            · dsimp only at hb; split_ifs at hb with hbr
              · cases hfind : entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 == b) with
                | none => simp [hfind] at hb
                | some eq_ =>
                  simp only [hfind, Option.map_some, Option.some.injEq] at hb; subst hb
                  have hmem := List.mem_of_find?_eq_some hfind
                  exact .inl (hmem_of_entry _ (hDll.keys_eq.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmem)))

end DCH.Unified.JoinDelete
