module
public import DCH.Unified.Merger.DisjointCoreWindow.EditRetire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

variable {M : PointerMachine} {s t : M.State} {i j : ℕ}

def Releases (u : M.State) (i : ℕ) : Prop :=
  ∃ p k, M.code u.pc = .release p k ∧ u.reg p = .ptr i ∧ i ∈ u.heap

private theorem retained (ok : M.step s = some t) (m : i ∈ s.heap)
    (skip : ¬ Releases s i) : i ∈ t.heap := by
  cases op : M.code s.pc with
  | halt => simp [step,op] at ok
  | clear | constant | copy | equal =>
    simp [step,op] at ok
    subst t
    exact m
  | alloc =>
    simp [step,op] at ok
    subst t
    exact Finmap.mem_insert.mpr (.inr m)
  | less a b _ _ | arithmetic _ a b _ _ =>
    cases ha : s.reg a <;> cases hb : s.reg b <;> simp [step,op,ha,hb] at ok
    subst t
    exact m
  | read a _ _ _ | write a _ _ _ =>
    cases ha : s.reg a with
    | ptr addr =>
      cases lk : s.heap.lookup addr <;> simp [step,op,ha,lk] at ok
      subst t
      first | exact m | exact Finmap.mem_insert.mpr (.inr m)
    | _ => simp [step,op,ha] at ok
  | release p k =>
    cases hp : s.reg p with
    | ptr addr =>
      have ne : i ≠ addr := fun e => skip ⟨p,k,op,hp.trans (congrArg Word.ptr e.symm),m⟩
      by_cases live : addr ∈ s.heap <;> simp [step,op,hp,live] at ok
      subst t
      exact Finmap.mem_erase.mpr ⟨ne,m⟩
    | _ => simp [step,op,hp] at ok

private theorem unique (left : Releases s i) (right : Releases s j) : i = j := by
  obtain ⟨p,k,hp,lp,_⟩ := left
  obtain ⟨q,l,hq,lq,_⟩ := right
  rw [hp] at hq
  cases hq
  exact Word.ptr.inj (lp.symm.trans lq)

private theorem released_set {ops states} (path : M.transitions.Execution s ops t states)
    (stop : M.code t.pc = .halt) :
    ∃ gone : Finset ℕ, gone.card ≤ ops.length ∧ ∀ i, i ∈ gone ↔ ∃ u ∈ states, Releases u i := by
  induction path with
  | refl =>
    refine ⟨∅,by simp,fun i => iff_of_false (by simp) ?_⟩
    rintro ⟨u,m,_,_,op,_⟩
    cases List.mem_singleton.mp m
    rw [stop] at op
    contradiction
  | @stepL s mid t pc ops states st rest ih =>
    obtain ⟨gone,le,mem⟩ := ih stop
    by_cases hit : ∃ i, Releases s i
    · obtain ⟨i,hi⟩ := hit
      refine ⟨insert i gone,(Finset.card_insert_le ..).trans (Nat.succ_le_succ le),fun j => ?_⟩
      rw [Finset.mem_insert,mem]
      constructor
      · rintro (rfl|⟨u,m,a⟩)
        · exact ⟨_,List.mem_cons_self,hi⟩
        exact ⟨_,.tail _ m,a⟩
      rintro ⟨u,m,a⟩
      rcases List.mem_cons.mp m with rfl|m
      · exact .inl (unique a hi)
      exact .inr ⟨_,m,a⟩
    refine ⟨gone,le.trans (Nat.le_succ _),fun i => ?_⟩
    rw [mem]
    constructor
    · rintro ⟨u,m,a⟩
      exact ⟨_,.tail _ m,a⟩
    rintro ⟨u,m,a⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact False.elim (hit ⟨_,a⟩)
    exact ⟨_,m,a⟩

private theorem seen {ops states} (path : M.transitions.Execution s ops t states) :
    s ∈ states := by cases path <;> exact List.mem_cons_self

private theorem temporary {ops states} (path : M.transitions.Execution s ops t states)
    (live : ∃ u ∈ states, i ∈ u.heap) (gone : i ∉ t.heap) : ∃ u ∈ states, Releases u i := by
  induction path with
  | refl =>
    obtain ⟨u,m,h⟩ := live
    cases List.mem_singleton.mp m
    exact (gone h).elim
  | @stepL s mid t pc ops states st rest ih =>
    by_cases skip : Releases s i
    · exact ⟨s,List.mem_cons_self,skip⟩
    have later : ∃ u ∈ states, i ∈ u.heap := by
      obtain ⟨u,m,h⟩ := live
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨mid,seen rest,retained st.2 h skip⟩
      exact ⟨u,m,h⟩
    obtain ⟨u,m,op⟩ := ih later gone
    exact ⟨u,.tail _ m,op⟩

/-- The bound counts real release instructions, including transient allocations. -/
theorem audit {P : Routine R_win 10} {a b : Store R_win 10} {work peak : ℕ}
    (run : P.Runs a b work peak) :
    ∃ last, P.code last = .halt ∧ ∃ call : P.machine.Call (P.state P.first a) (P.state last b),
      call.time ≤ work ∧ call.space ≤ peak ∧ ∃ gone : Finset ℕ, gone.card ≤ call.time ∧
      (∀ i, i ∈ gone ↔ ∃ u ∈ call.states, Releases u i) ∧
      ∀ i, (i ∈ a.heap ∨ ∃ u ∈ call.states, i ∈ u.heap) → i ∉ b.heap → i ∈ gone := by
  obtain ⟨last,halt,trace⟩ := run
  obtain ⟨call,time,space⟩ := trace.call halt
  obtain ⟨gone,le,mem⟩ := released_set call.exec call.halted
  refine ⟨last,halt,call,time,space,gone,le,mem,fun i live off => (mem i).mpr ?_⟩
  exact temporary call.exec (live.elim (fun h => ⟨_,seen call.exec,h⟩) id) off

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
