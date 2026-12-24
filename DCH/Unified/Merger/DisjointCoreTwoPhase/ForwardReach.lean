module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardBranch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Phase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open Dispatch Crossing Fusion
open scoped Classical

def beforeCommit : Machine := .seq (port 27) (prepare.toRoutine (port 27)) forwardStep

structure Arrived (s a : State) (z : SiteData) (sites : List SiteData) (spent k : ℕ) : Prop where
  run : beforeCommit.Runs s a k (s.size + forwardSpace z (action z))
  data : ∃ u p q l r w, Popped (ready s w) u z p q l r w ∧
    ForwardOutput (ready s w) u a z l r w (action z) sites spent

def Readable (a : State) := saved a (arg 2) = .nil ∨
  ∃ n d k w, saved a (arg 2) = .ptr n ∧ a.heap.lookup n = some (half true d k n w)

structure Registers (s t : State) : Prop where
  zero : saved s (arg 9) = .nil → saved t (arg 9) = .nil
  fixed : ∀ i : Fin R_core, 10 ≤ i.val → i ≠ Emit.source 3 → saved t i = saved s i

inductive ForwardReach (start : State) (xs : List SiteData) : State → Queue → Prop
  | base : ForwardReach start xs start (input xs)
  | step {s a t z tail done tested picked sites spent k}
      (prior : ForwardReach start xs s ⟨z::tail,done,tested,picked⟩)
      (arrived : Arrived s a z sites spent k)
      (commitRun : commit.Runs a t 9 a.size) (bank : Registers a t) :
      ForwardReach start xs t (next (action z) tail done sites tested picked spent)

structure ForwardValid (start : State) (xs : List SiteData) (limit rays picks : ℕ) : Prop where
  zero : saved start (arg 9) = .nil
  cap : ∀ {s b}, ForwardReach start xs s b → s.size ≤ limit ∧ b.tested ≤ rays ∧ b.picked ≤ picks
  empty : ∀ {s done a b}, ForwardReach start xs s ⟨[],done,a,b⟩ →
    s.reg (port 0) = .nil ∧ saved s (arg 2) = .nil
  live : ∀ {s z tail done a b}, ForwardReach start xs s ⟨z::tail,done,a,b⟩ →
    s.size + forwardSpace z (action z) ≤ limit ∧ s.reg (port 0) = .ptr z.addr ∧
    ∃ p q l r w, SiteReady (ready s w) z p q l r w
  pending : ∀ {s z tail done a b u sites spent k}, ForwardReach start xs s ⟨z::tail,done,a,b⟩ →
    saved s (arg 2) ≠ .nil → Arrived s u z sites spent k → Readable u

variable {start s a t : State} {xs sites : List SiteData} {z : SiteData} {spent k : ℕ} {b : Queue}

theorem Arrived.readable (h : Arrived s a z sites spent k) (blank : saved s (arg 2) = .nil) :
    Readable a := by
  obtain ⟨u,p,q,l,r,w,pop,out⟩ := h.data
  have prev : saved u (arg 2) = .nil := by
    rw [pop.bank,← blank]
    simp (disch := apply slots_ne;decide) only [ready,reg_saved,Store.put,Function.update_of_ne]
  generalize action z = act at out
  cases out with
  | ordinary result | miss _ _ result =>
    exact .inl ((result.fixed _ (by decide) (by decide) (by decide)).trans prev)
  | @hit b y t c v i j m n _ _ _ _ result _ _ _ rows =>
    cases b
    · left
      rw [rows.bank,Function.update_of_ne (by decide : arg 2 ≠ destination false)]
      exact (result.fixed _ (by decide) (by decide) (by decide)).trans prev
    exact .inr ⟨n,reverseEnd c true v i j,m,saved t (arg 8),
      by rw [rows.bank];exact Function.update_self ..,by rw [rows.heap];exact Finmap.lookup_insert _⟩

theorem Arrived.bank (h : Arrived s a z sites spent k) :
    saved a (arg 9) = .nil ∧ Registers s a := by
  obtain ⟨u,p,q,l,r,w,pop,out⟩ := h.data
  have nil : saved a (arg 9) = .nil := by
    rw [out.fixed _ (by decide) (by decide) (by decide) (by decide),pop.bank]
    exact Function.update_self ..
  refine ⟨nil,fun _ => nil,?_⟩
  intro i hi e
  have off (j : Fin R_core) (le : j.val < 10) : i ≠ j := fun eq => (Nat.not_lt_of_le hi) (eq.symm ▸ le)
  rw [out.fixed i (off _ (by decide)) (off _ (by decide)) e (off _ (by decide)),pop.bank,
    ready_fixed _ _ i hi]

theorem Registers.trans (h : Registers s a) (g : Registers a t) : Registers s t :=
  ⟨g.zero ∘ h.zero,fun i hi e => (g.fixed i hi e).trans (h.fixed i hi e)⟩

theorem Reach.registers (h : Reach start xs s b) : Registers start s := ⟨h.zero,h.fixed⟩

theorem ForwardReach.registers (seen : ForwardReach start xs s b) : Registers start s := by
  induction seen with
  | base => exact ⟨id,fun _ _ _ => rfl⟩
  | step _ arrived _ bank ih => exact (ih.trans arrived.bank.2).trans bank

theorem Readable.run (h : Readable a) (zero : saved a (arg 9) = .nil) :
    ∃ t, commit.Runs a t 9 a.size ∧ Registers a t := by
  rcases h with blank|⟨n,d,m,w,cur,row⟩
  · exact ⟨a,(commit_empty blank zero).mono (by decide) le_rfl,id,fun _ _ _ => rfl⟩
  by_cases done : a.reg (port 0) = w
  · obtain ⟨t,go,_,_,bank⟩ := commit_runs cur zero row done
    have keep (i : Fin R_core) (hi : 9 ≤ i.val) : saved t i = saved a i := by
      have off (j : Fin R_core) (lt : j.val < 9) : i ≠ j :=
        fun eq => (Nat.not_lt_of_le hi) (eq.symm ▸ lt)
      rw [bank,Function.update_of_ne (off _ (by decide)),Function.update_of_ne (off _ (by decide))]
    exact ⟨t,go,fun nil => (keep _ (by decide)).trans nil,fun i hi _ => keep i (by omega)⟩
  obtain ⟨go,bank,_⟩ := commit_pending cur zero row done
  exact ⟨_,go.mono (by decide) le_rfl,fun nil => by rw [bank,nil],fun _ _ _ => by rw [bank]⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Phase
