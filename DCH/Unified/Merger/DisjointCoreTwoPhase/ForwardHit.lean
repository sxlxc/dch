module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardRoute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open FingerTree24SplitJoin (Rep)
open SplitterFast (fastSplitter)
open GuardWindowBridge Schedule Crossing Dispatch DCH.Unified.JoinDelete
open scoped Classical

namespace Walk
variable {s : State} {f phy : Heap} {z : SiteData} {b : Bool} {c : Crossing.Contact} {v : Loc}
    {pool : Finset Point} {es : Entries} {events : List Event} {p q l r w : Word}

theorem produce_runs {n : ℕ} {pre xs : SplitterIO.Entries} {x : ℝ × Word}
    {vs : List Loc} {ks : List ℝ}
    (a : Discovery (aimed s z b) f z b c v)
    (issueData : NewIssue (aimed s z b) f z b c v phy pool es events)
    (pos : (low s).reg 0 = .ptr z.addr) (head : f.lookup z.addr = some (siteRow z p q l r))
    (cursor : saved s anchor = .ptr z.addr) (key : target s z b = x.2)
    (tail : saved s (arg 8) = w) (live : x.2 ≠ .nil) (first : ∀ y ∈ pre, y.2 ≠ x.2)
    (rep : Rep z.handle p q z.entries n z.storage) (part : Split s.heap z.storage f)
    (phi : z.splitterPhi = fastSplitter.openPhi z.entries n)
    (cut : z.entries = traversal b (pre ++ x::xs)) (len : z.keys.length = z.inner.length)
    (rest : ks.zip (vs.map fun v => Word.ptr v.cache) = traversal b xs)
    (size : ks.length = vs.length) :
    ∃ t u k y i j m h, (Phase.forwardBranch (.walk b)).Runs s u (k+59) (s.size+6) ∧
      Fragment t u b c v i j m h ∧ Result t z y b c l r w ∧
      Emitted t c b v phy pool es events ∧ y.inner.length < z.inner.length ∧
      (∀ i, i ≠ Emit.source 3 → i ≠ arg 7 → saved t i = saved s i) ∧
      k + siteReserve y ≤ siteReserve z ∧ y.addr = z.addr := by
  obtain ⟨t,k,y,run,res,out,short,keep,pay⟩ := Crossing.emit_runs a issueData (aimed_pos pos b) head
    ((aimed_keep _ _ _ _ (by decide)).trans cursor) ((aimed_target ..).trans key)
    ((aimed_keep _ _ _ _ (by decide)).trans tail) live first rep part phi cut len rest size
  obtain ⟨d,lk⟩ := a.bound
  rw [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1] at lk
  have zero : saved (aimed s z b) (arg 9) = .nil := by
    have h := issueData.zero
    cases b <;> simpa +decide [staged,saved,Store.extra,Store.put,slot] using h
  rw [aimed_keep _ _ _ _ (by decide)] at zero
  have ne : saved (aimed s z b) (arg 7) ≠ saved (aimed s z b) (arg 9) := by
    rw [aimed_keep _ _ _ _ (by decide : arg 9 ≠ arg 7),zero,aimed_target,key]
    exact live
  obtain ⟨u,i,j,m,h,push,built⟩ := pushHalf_runs out
  have step : (withFragment b).Runs (aimed s z b) u (k+1+53) (s.size+6) :=
    (Routine.seq_runs (port 27) run push).mono le_rfl
      (by have peak : t.size ≤ s.size+2 := run.output_size;change max (s.size+2) _ ≤ _;omega)
  have one := read_runs pos ((swapSplit part).read head) (b:=b) ⟨d,(swapSplit part).read lk⟩
  exact ⟨t,u,k,y,i,j,m,h,(Routine.seq_runs (port 27) one
    (ifEq_false (P:=allReversed b) ne step)).mono (by omega)
    (by change max s.size (max s.size (s.size+6)) ≤ _;omega),built,res,out,short,
    fun i e diff => (keep i e).trans (aimed_keep _ _ _ _ diff),pay⟩

end Walk

namespace Crossing
variable {s t : State} {c : Contact} {v : Loc} {i j k n : ℕ} {b : Bool}

/-- Observe the continuation without changing the worklist. In the suffix
case the residual head is distinct from the saved successor. -/
theorem Fragment.check (a : Fragment s t b c v i j k n)
    (blank : saved s (arg 2) = .nil) (zero : saved s (arg 9) = .nil)
    (more : b = true → s.reg (port 0) ≠ saved s (arg 8)) :
    ∃ u, commit.Runs t u 4 t.size ∧ Fragment s u b c v i j k n := by
  have nil : saved t (arg 9) = .nil := by
    rw [a.bank,Function.update_of_ne _];exact zero
    cases b <;> decide
  cases b with
  | false =>
    have prev : saved t (arg 2) = .nil := by
      rw [a.bank,Function.update_of_ne (by decide : arg 2 ≠ destination false),blank]
    exact ⟨t,(commit_empty prev nil).mono (by decide) le_rfl,a⟩
  | true =>
    have key : saved t (arg 2) = .ptr n := by rw [a.bank];exact Function.update_self ..
    obtain ⟨run,bank,head⟩ := commit_pending (d:=reverseEnd c true v i j) (k:=k)
      (w:=saved s (arg 8)) key nil (by rw [a.heap];exact Finmap.lookup_insert _)
      (by rw [a.head];exact more rfl)
    exact ⟨_,run,a.line,a.bound,a.cut,a.header,a.heap,head.trans a.head,bank.trans a.bank⟩

end Crossing
end DCH.Unified.Merger.DisjointCoreTwoPhase
