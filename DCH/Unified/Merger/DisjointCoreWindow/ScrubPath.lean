module
public import DCH.Unified.Merger.DisjointCoreWindow.Affected
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open FingerTree24Mut (Step)
open ArchivePath

namespace Scrubbing

structure Job where
  port : Port
  path : List (Fin 10)
  cut : Bool

/-- Register 4 protects the old cache address against reuse after release.
Set it to nil when the pivot is demoted in place. -/
def follow : List (Fin 10) → Step 124 10
  | [] => .skip
  | j :: js => .ifEq 2 0 .skip (.ifEq 2 4 (.clear 2) (.seq (.read 2 j 2) (follow js)))

def visit (q : Job) : Step 124 10 :=
  .seq (.copy q.port 2) (.seq (follow q.path) (.ifEq 2 0 .skip (scrubFields (siteFields q.cut))))

def batch : List Job → Step 124 10
  | [] => .skip
  | q :: qs => .seq (visit q) (batch qs)

def ends (p : Port) (j : Fin 10) : List Job :=
  [⟨p,[j,1,6,6],false⟩,⟨p,[j,2,2,6,6],false⟩,⟨p,[j,2,4],true⟩]

def jobs : List Job :=
  [⟨45,[],true⟩,⟨46,[],true⟩,⟨47,[],true⟩] ++
    sitePorts.flatMap fun p => ends p 2 ++ ends p 3

abbrev KindAt := ℕ → Option Bool

/-- Proof of a read-only path. Its intermediate addresses exclude both
families of mutable indices. The last hop may be absent. -/
inductive Route (h : Heap) (kind : KindAt) (retired : Word) :
    Word → List (Fin 10) → Word → Prop
  | done (w) : Route h kind retired w [] w
  | nil (js) : Route h kind retired .nil js .nil
  | stop (j js) : Route h kind retired retired (j :: js) .nil
  | hop {i row j js w} (ne : Word.ptr i ≠ retired) (off : kind i = none)
      (lk : h.lookup i = some row) (more : Route h kind retired (row j) js w) :
      Route h kind retired (.ptr i) (j :: js) w

variable {s : State} {h g f : Heap} {kind : KindAt} {w v old : Word} {js : List (Fin 10)}

theorem Route.move (p : Route h kind old v js w)
    (eq : ∀ i, kind i = none → g.lookup i = h.lookup i) : Route g kind old v js w := by
  induction p with
  | done => exact .done _
  | nil => exact .nil _
  | stop => exact .stop _ _
  | hop ne off lk _ ih => exact .hop ne off ((eq _ off).trans lk) ih

theorem follow_exec (sp : Split s.heap h f) (zero : s.reg 0 = .nil) (guard : s.reg 4 = old)
    (cur : s.reg 2 = v) (p : Route h kind old v js w) :
    (follow js).exec s = some (s.put 2 w) := by
  induction p generalizing s with
  | done => simp [follow,Step.exec,Store.put,← cur]
  | nil js =>
    cases js <;> simp [follow,Step.exec,zero,cur,show s.put 2 .nil = s by
      rw [← cur];simp [Store.put]]
  | stop =>
    by_cases e : old = .nil
    · rw [e] at cur
      simp [follow,Step.exec,zero,cur,show s.put 2 .nil = s by rw [← cur];simp [Store.put]]
    simp [follow,Step.exec,cur,zero,guard,e]
  | @hop i row j js w ne off lk more ih =>
    have step := ih (s:=s.put 2 (row j)) sp zero guard rfl
    simp only [follow,Step.exec,zero,cur,guard,ne,sp.read lk,reduceCtorEq,ite_false,
      Option.pure_def]
    simpa [Store.put] using step

theorem cleaned_twice (ws : List Word) (js : List (Fin 10)) (r : Row) :
    cleaned ws js (cleaned ws js r) = cleaned ws js r := by
  funext j
  by_cases m : j ∈ js <;> by_cases n : r j ∈ ws <;> simp [cleaned,clean,m,n]

end Scrubbing

end DCH.Unified.Merger.DisjointCoreWindow
