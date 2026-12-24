module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete

def view (s : State) (root tag : Word) :=
  ((s.put (port 0) root).put (port 1) tag).put (port 2) (.scalar 2)

theorem view_saved (s : State) (root tag : Word) : saved (view s root tag) = saved s := by
  funext i
  simp only [view,reg_saved,Store.put,Function.update_of_ne (apart _ _)]

variable {s : State} {z : SiteData} {p w tag : Word}

def TagAt (h : Heap) (root tag : Word) :=
  (root = .nil ∧ tag = .nil) ∨ ∃ i r, root = .ptr i ∧ h.lookup i = some r ∧ r 9 = tag

theorem inspect_runs (cur : saved s (arg 3) = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (head : s.heap.lookup z.addr = some (siteRow z p w)) (read : TagAt s.heap z.handle tag) :
    (inspectHandle.toRoutine (port 27)).Runs s (view s z.handle tag) 6 s.size := by
  rw [reg_saved] at cur zero
  have root : siteRow z p w .nil .nil .nil 4 = z.handle := rfl
  apply (Step.sound inspectHandle (port 27) ?_).1
  rcases read with ⟨nil,rfl⟩|⟨i,r,ptr,row,rfl⟩
  · simp [inspectHandle,Step.seqList,Step.exec,cur,head,root,view,Store.put,apart,zero,nil]
  simp [inspectHandle,Step.seqList,Step.exec,cur,head,root,view,Store.put,apart,zero,ptr,row]

theorem regular_runs {t : State} {k : ℕ}
    (cur : saved s (arg 3) = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (head : s.heap.lookup z.addr = some (siteRow z p w)) (read : TagAt s.heap z.handle tag)
    (run : (DCH.Unified.JoinDelete.ifEq (port 1) (port 2) consumeJoined (retain.toRoutine (port 27))).Runs
      (view s z.handle tag) t k s.size) : packBody.Runs s t (k+10) s.size := by
  let u := s.put (port 0) .nil
  have bank : saved u = saved s := by funext i;exact Function.update_of_ne (apart _ _) ..
  have one := rRead_runs s (slot (arg 3)) 7 (port 0) cur head
  have two := inspect_runs (s:=u) (by rw [bank,cur]) (by rw [bank,zero]) head read
  have eq : view u z.handle tag = view s z.handle tag := by simp [u,view,Store.put]
  rw [eq] at two
  have test : u.reg (port 0) = u.reg (slot (arg 9)) := by
    change u.reg (port 0) = saved u (arg 9)
    rw [bank,zero];simp [u,Store.put]
  have yes := ifEq_true (Q:=reversedBody) test (Routine.seq_runs (port 27) two run)
  exact (Routine.seq_runs (port 27) one yes).mono (by omega)
    (by change max s.size (max s.size (max s.size s.size)) ≤ _;omega)

theorem joined_view {h d : Heap}
    {c : ProtectedColoring z.entries.length}
    (cur : saved s (arg 3) = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (part : Split s.heap ((z.storage ∪ h).insert z.addr (siteRow z p w)) d)
    (tree : SplitterFast.Wrapped true SplitterFast.JoinedRep z.handle z.entries c z.splitterPhi z.storage)
    (fresh : z.addr ∉ z.storage ∪ h) :
    let u := view s z.handle (.scalar 2)
    ∀ {t}, consumeJoined.Runs u t 93 s.size → packBody.Runs s t 108 s.size := by
  intro u t run
  have tag : TagAt s.heap z.handle (.scalar 2) := by
    obtain ⟨v,b,⟨n,eq,_,hp⟩,_⟩ := tree
    have lk : z.storage.lookup n = some (SplitterFast.snap v true) := by
      rw [hp];exact Finmap.lookup_insert _
    exact .inr ⟨n,_,eq,part.read (Divide.include_insert fresh _ _ _ (TieBookWrapper.leftRead lk)),rfl⟩
  have test : u.reg (port 1) = u.reg (port 2) := by simp +decide [u,view,Store.put]
  apply (regular_runs cur zero (part.read (Finmap.lookup_insert _)) tag (k:=94) ?_).mono (by decide) le_rfl
  exact (ifEq_true test run).mono le_rfl (max_le le_rfl le_rfl)

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
