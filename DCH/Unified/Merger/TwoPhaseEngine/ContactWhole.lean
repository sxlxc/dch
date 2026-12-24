module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactAttach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open GuardWindowBridge Schedule CertRefine Fusion
variable {a b : Event} {h g : Heap} {r : Exact.Query} {events : List Event}


def pushWhole : Machine :=
  .seq (port 27) (rCopy (slot (Emit.source 3)) (port 11))
    (.seq (port 27) ((mirrorEnd true).toRoutine (port 27))
      (.seq (port 27) (saveEast.toRoutine (port 27))
        (.seq (port 27) ((mirrorEnd false).toRoutine (port 27)) (attach.toRoutine (port 27)))))

structure Pushed (s t : State) (q r : Exact.Query) (job : BandJob) (g : Heap) : Prop where
  cursor : t.reg (port 0) = saved s (arg 5)
  bank : saved t = Function.update (saved s) (arg 3) (.ptr job.addr)
  heap : t.heap = g.insert job.addr (job.raw (saved s (arg 3)))
  fresh : job.addr ∉ g
  keep : Seed.Contains s.heap g
  alloc : ∃ k n i j, k ∉ s.heap ∧ n ∉ s.heap.insert k (lineRow (reflected r k)) ∧
    i ∉ (s.heap.insert k (lineRow (reflected r k))).insert n (boundRow job.hi) ∧
    j ∉ ((s.heap.insert k (lineRow (reflected r k))).insert n (boundRow job.hi)).insert
      i (lineRow (reflected q i)) ∧
    job.hi = descriptor true r k n ∧ job.lo = descriptor false q i j ∧
    g = (((s.heap.insert k (lineRow (reflected r k))).insert n (boundRow job.hi)).insert
      i (lineRow (reflected q i))).insert j (boundRow job.lo)
  rows : ∃ i j k n, job = whole (descriptor false q i j) (descriptor true r k n) job.addr ∧
    g.lookup i = some (lineRow (reflected q i)) ∧ g.lookup j = some (boundRow job.lo) ∧
    g.lookup k = some (lineRow (reflected r k)) ∧ g.lookup n = some (boundRow job.hi) ∧
    g = (((s.heap.insert k (lineRow (reflected r k))).insert n (boundRow job.hi)).insert
      i (lineRow (reflected q i))).insert j (boundRow job.lo)

theorem pushWhole_runs (west : Ticket s.heap a false q) (east : Ticket s.heap b true r)
    (head : saved s (Emit.source 3) = .ptr b.slot) (link : b.row 3 = .ptr a.slot) :
    ∃ t job g, pushWhole.Runs s t 81 (s.size+5) ∧ Hardware.Audited pushWhole s t 81 (s.size+5) ∧
      Pushed s t q r job g := by
  let start := s.put (port 11) (saved s (Emit.source 3))
  have cp := rCopy_runs s (slot (Emit.source 3)) (port 11)
  have pos : start.reg (port 11) = .ptr b.slot := by simp [start,Store.put,head]
  have sv : saved start = saved s := by funext i;simp [reg_saved,start,Store.put,apart]
  obtain ⟨u,k,n,first,one⟩ := mirrorEnd_runs (s:=start) east pos
  have move := saveEast_runs ((one.high 11 (by decide)).trans pos)
    (one.contains _ _ east.event) link
  obtain ⟨v,i,j,second,two⟩ := mirrorEnd_runs (s:=shiftTicket u a)
    (west.mono one.contains) (by simp [shiftTicket,Store.put])
  have ep : v.reg (port 9) = .ptr n := by
    rw [two.high _ (by decide)]
    simp +decide [shiftTicket,Store.put,one.ptr]
  have ea : v.reg (port 10) = .ptr (far true r).addr := by
    rw [two.high _ (by decide)]
    simp +decide [shiftTicket,Store.put,one.addr]
  obtain ⟨t,z,last,off,hp,bank,cursor⟩ := attach_runs (lo:=descriptor false q i j)
    (hi:=descriptor true r k n) two.ptr two.addr ep ea
  have usize : u.size ≤ s.size+2 := first.output_size
  have vsize : v.size ≤ u.size+2 := second.output_size
  have run : pushWhole.Runs s t 81 (s.size+5) := (Routine.seq_runs _ cp (Routine.seq_runs _ first
    (Routine.seq_runs _ move (Routine.seq_runs _ second last)))).mono le_rfl
      (by change max s.size (max (s.size+2) (max u.size (max (u.size+2) (v.size+1)))) ≤ _;omega)
  rw [two.bank,shiftTicket.bank,one.bank,sv] at bank hp cursor
  refine ⟨_,whole (descriptor false q i j) (descriptor true r k n) z,v.heap,run,
    Hardware.audited run,cursor,bank,hp,off,fun _ _ lk => two.contains _ _ (one.contains _ _ lk),
    ?_,i,j,k,n,rfl,two.rows.1,two.rows.2,two.contains _ _ one.rows.1,two.contains _ _ one.rows.2,?_⟩
  · have hp' : (shiftTicket u a).heap = _ := one.heap
    have fresh := two.line
    have next := two.bound
    rw [hp'] at fresh next
    exact ⟨k,n,i,j,one.line,one.bound,fresh,next,rfl,rfl,by rw [two.heap,hp'];rfl⟩
  rw [two.heap]
  simp only [shiftTicket,Store.put,one.heap];rfl

variable {job : BandJob} {S T : Finset Point} {H : Finset Shortcut}

theorem Pushed.batch (push : Pushed s t q r job g) (e d : EdgeEquality S T H) :
    ReverseBatch t.heap (saved t (arg 3)) [.reversed (.equality e) (.equality d)]
      g (saved s (arg 3)) (some (e,d,job)) := by
  rw [push.heap,push.bank,Function.update_self]
  refine .whole push.fresh ?_
  obtain ⟨_,_,_,_,eq,_,lk,_⟩ := push.rows
  exact fun same => push.fresh (same.symm ▸ (show job.lo.addr ∈ g by
    rw [show job.lo.addr = _ from congrArg (fun v : BandJob => v.lo.addr) eq]
    exact Finmap.mem_of_lookup_eq_some lk))

end DCH.Unified.Merger.TwoPhaseEngine.Contact
