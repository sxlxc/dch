module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Enqueue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DCH.Unified.JoinDelete (repeatWhileNeq whileNeq_step whileNeq_done)
open FingerTree24SplitJoin (Rep)
open SplitterIO (Entries)

def traversal (back : Bool) (xs : Entries) := if back then xs.reverse else xs

def walkThroughRoutine (back : Bool) : Machine :=
  repeatWhileNeq (port 30) (slot (arg 7)) (port 27) (embed (walkDelete back))

variable {s : State} {back : Bool} {p : ℕ} {h f : Heap} {x : ℝ × Word} {xs : Entries}

theorem walkOne (rep : Rep ((low s).reg 0) ((low s).reg 24) ((low s).reg 25)
    (traversal back (x::xs)) p h) (part : Split s.heap h f) :
    ∃ t k q g, (embed (walkDelete back)).Runs s t k s.size ∧
      saved t = saved s ∧ Split t.heap g f ∧
      Rep ((low t).reg 0) ((low t).reg 24) ((low t).reg 25) (traversal back xs) q g ∧
      t.reg (port 29) = .scalar x.1 ∧ t.reg (port 30) = x.2 ∧
      k + coreOracleCost + 64 + walkReserve (traversal back xs) q ≤
        walkReserve (traversal back (x::xs)) p := by
  have ne : traversal back (x::xs) ≠ [] := by cases back <;> simp [traversal]
  have rm : removed back (traversal back (x::xs)) = some x := by
    cases back <;> simp [traversal,removed]
  have rem : remainder back (traversal back (x::xs)) = traversal back xs := by
    cases back <;> simp [traversal,remainder]
  obtain ⟨u,q,g,k,run,sp,tree,key,val,paid⟩ := walkDelete_runs (s:=low s) back ne rep part
  rw [rm] at key val
  rw [rem] at tree paid
  obtain ⟨t,go,out,bank⟩ := embed_runs run
  refine ⟨t,k,q,g,go,bank,?_,?_,?_,?_,paid⟩
  · change Split (low t).heap _ _
    rwa [out]
  · rwa [out]
  · change (low t).reg 29 = _
    rw [out];exact key
  change (low t).reg 30 = _
  rw [out];exact val

/-- Delete through the first occurrence of a known cache in either direction.
The loop test uses the returned payload. Every iteration funds its own
control overhead and retains an oracle allowance for the removed item. -/
theorem walkThroughRoutine_runs {pre : Entries}
    (rep : Rep ((low s).reg 0) ((low s).reg 24) ((low s).reg 25)
      (traversal back (pre ++ x::xs)) p h) (part : Split s.heap h f)
    (target : saved s (arg 7) = x.2) (start : s.reg (port 30) ≠ x.2)
    (first : ∀ y ∈ pre, y.2 ≠ x.2) :
    ∃ t k q g, (walkThroughRoutine back).Runs s t k s.size ∧
      saved t = saved s ∧ Split t.heap g f ∧
      Rep ((low t).reg 0) ((low t).reg 24) ((low t).reg 25) (traversal back xs) q g ∧
      t.reg (port 29) = .scalar x.1 ∧ t.reg (port 30) = x.2 ∧
      k + 58 + coreOracleCost * (pre.length+1) + walkReserve (traversal back xs) q ≤
        walkReserve (traversal back (pre ++ x::xs)) p := by
  induction pre generalizing s p h with
  | nil =>
    obtain ⟨t,k,q,g,go,bank,sp,tree,key,val,paid⟩ := walkOne rep part
    have ne : s.reg (port 30) ≠ s.reg (slot (arg 7)) := by change _ ≠ saved s (arg 7); rwa [target]
    have stop : t.reg (port 30) = t.reg (slot (arg 7)) := by
      change _ = saved t (arg 7)
      rw [bank,target,val]
    exact ⟨t,_,q,g,(whileNeq_step ne go (whileNeq_done stop)).mono le_rfl
      (by have := go.output_size;omega),bank,sp,tree,key,val,by simp;omega⟩
  | cons y pre ih =>
    obtain ⟨u,k,q,g,go,bank,sp,tree,_,val,paid⟩ := walkOne rep part
    have ne : s.reg (port 30) ≠ s.reg (slot (arg 7)) := by change _ ≠ saved s (arg 7); rwa [target]
    obtain ⟨t,l,r,a,run,keep,post,fin,key,out,cost⟩ := ih tree sp (by rw [bank,target])
      (by rw [val];exact first _ List.mem_cons_self) (fun i m => first i (.tail _ m))
    refine ⟨t,_,r,a,(whileNeq_step ne go run).mono le_rfl (by have := go.output_size;omega),
      keep.trans bank,post,fin,key,out,?_⟩
    change k + coreOracleCost + 64 + walkReserve (traversal back (pre ++ x::xs)) q ≤
      walkReserve (traversal back (y::(pre ++ x::xs))) p at paid
    rw [List.length_cons,Nat.mul_succ,List.cons_append]
    omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
