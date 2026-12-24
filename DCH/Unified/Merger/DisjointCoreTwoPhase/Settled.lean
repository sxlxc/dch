module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Phases
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch
namespace Phase

def Settled (z : SiteData) :=
  z.closed = true ∧ debt z.lo.kind = 0 ∧ debt z.hi.kind = 0 ∧
  ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage

def Archived (z : SiteData) :=
  Settled z ∨ ∃ y b, (boundary y b).kind = .inverted ∧ z = Walk.fragment y

theorem ready_kinds {z : SiteData} (h : action z = .terminal ∨ action z = .probe z.closed) :
    debt z.lo.kind = 0 ∧ debt z.hi.kind = 0 := by
  unfold action choose at h
  have ok (k : Kind) (i : Word.scalar k.code ≠ .scalar Kind.inverted.code)
      (a : Word.scalar k.code ≠ .scalar Kind.awaiting.code) : debt k = 0 := by
    cases k <;> first | rfl | exact False.elim (i rfl) | exact False.elim (a rfl)
  split_ifs at h <;> first | exact ⟨ok _ (by assumption) (by assumption),
    ok _ (by assumption) (by assumption)⟩ | simp at h

variable {s u t : State} {z : SiteData} {l r w : Word}
    {act : Action} {sites : List SiteData} {spent : ℕ}

theorem archived (out : LocalOutput s u t z l r w act sites spent) (tag : action z = act) :
    (∀ x ∈ stored act sites, Archived x) ∧
    (pending act sites).length + (stored act sites).length = 1 + selections act sites := by
  cases out with
  | ray => simp [stored,archive,pending,selections]
  | walk res => simp [stored,pending,hit_pending res,selections]
  | @reversed b _ _ _ _ _ data =>
    simp only [stored,pending,miss_stored data.inverted,ite_true,List.mem_singleton,forall_eq]
    exact ⟨.inr ⟨z,b,data.inverted,rfl⟩,rfl⟩
  | reopen => simp [stored,archive,pending,selections]
  | terminal _ _ _ eq _ _ _ _ _ _ _ tree =>
    obtain ⟨a,b⟩ := ready_kinds (.inl tag)
    subst_vars
    simp only [stored,archive,ite_true,List.mem_singleton,forall_eq,pending,List.length_nil,
      List.length_cons,selections]
    exact ⟨.inl ⟨rfl,a,b,_,tree⟩,trivial⟩
  | probe _ answer _ =>
    rcases answer with ⟨_,root,q,h,rfl,tree,_⟩|⟨_,_,_,_,_,_,_,x,y,rfl,_⟩
    · obtain ⟨a,b⟩ := ready_kinds (.inr tag)
      refine ⟨?_,by simp [pending,stored,selections,archive]⟩
      intro x m
      simp [stored,archive] at m
      subst x
      exact .inl ⟨rfl,a,b,_,tree⟩
    simp [stored,archive,pending,selections]

theorem Reach.account {xs : List SiteData} {b : Queue} (reach : Reach s xs t b) :
    (∀ x ∈ b.done, Archived x) ∧ b.todo.length + b.done.length = xs.length + b.picked := by
  induction reach with
  | base => simp [input]
  | step _ _ _ out _ ih =>
    obtain ⟨ok,count⟩ := archived out rfl
    simp only [next,List.length_append,List.length_cons] at ih ⊢
    refine ⟨fun x m => (List.mem_append.mp m).elim (ok x) (ih.1 x),by omega⟩

end Phase

theorem PhaseResult.settled {s t : State} {xs : List SiteData} {b : Phase.Queue}
    {rays picks k : ℕ} (h : PhaseResult s t xs b rays picks k) :
    (∀ x ∈ b.done, Phase.Archived x) ∧ b.done.length = xs.length + b.picked := by
  simpa [h.empty] using h.visited.account

end DCH.Unified.Merger.DisjointCoreTwoPhase
