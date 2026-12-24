module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PendingLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

variable {s : State} {g h dead : Heap} {w p : Word} {hi : BoundRec} {z : SiteData}

theorem pending_cut (cur : Cursor s (.ptr z.addr) hi) (part : Split s.heap dead g)
    (rows : Cuts dead z p w) :
    ∃ t, pendingBody.Runs s t 380 s.size ∧ t.heap = g ∧ Cursor t w hi ∧
      ∀ i, i ≠ arg 3 → saved t i = saved s i := by
  let u := s.put (port 0) (.ptr z.addr)
  let v := u.put (slot (arg 3)) w
  have bank : saved u = saved s := by funext i;exact Function.update_of_ne (apart _ _) ..
  have pos : u.reg (port 0) = .ptr z.addr := by simp [u,Store.put]
  have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
    rw [← reg_saved,← reg_saved,cur.ptr,cur.zero];simp
  have one := rRead_runs s (slot (arg 3)) 7 (port 0) cur.ptr (part.read rows.head)
  have two := rRead_runs u (port 0) 1 (slot (arg 3)) pos (part.read rows.head)
  have ptr : v.reg (port 0) = .ptr z.addr :=
    (Function.update_of_ne (apart (arg 3) 0).symm w u.reg).trans pos
  obtain ⟨t,three,hp,_,keep⟩ := routine_runs (s:=v) part (by rw [ptr];exact rows.rows.owns)
  have cost : retired.rate * (1+dead.keys.card) ≤ 372 := by
    have cap : dead.keys.card ≤ 5 * [z].length := rows.rows.size.2
    rw [show retired.rate = 62 from rfl]
    simp only [List.length_singleton] at cap
    omega
  have same : u.reg (port 0) = u.reg (slot (arg 3)) := by rw [pos,← reg_saved,bank,cur.ptr]
  have cut := ifEq_true (Q:=ifEq (port 0) (slot (arg 9)) flushEnd inspectEnd) same
    (Routine.seq_runs (port 27) two three)
  have go := ifEq_false (P:=flushEnd) ne (Routine.seq_runs (port 27) one cut)
  have fixed (i) (e : i ≠ arg 3) : saved t i = saved s i := by
    rw [keep,← bank];exact Function.update_of_ne (slots_ne (fun d => e (Fin.ext d))) ..
  exact ⟨t,go.mono (by omega) (by change max s.size (max s.size (max s.size (max s.size s.size))) ≤ _;omega),
    hp,⟨by rw [keep];exact Function.update_self ..,(fixed _ (by decide)).trans cur.zero,
      (fixed _ (by decide)).trans cur.pending⟩,fixed⟩

/-- The pending register is flushed at the end of the tape or just before
an ordinary header. The next header remains in the live frame. -/
def Barrier (h : Heap) (w : Word) :=
  w = .nil ∨ ∃ i r, w = .ptr i ∧ h.lookup i = some r ∧ r 7 = .nil

theorem pending_stop (cur : Cursor s w hi) (bar : Barrier g w) (own : isolated hi .nil)
    (part : Split s.heap (descriptor hi .nil) g) :
    ∃ t, pendingLoop.Runs s t 102 s.size ∧ PackedAt s t g w (saved s (cell 25)) := by
  suffices ∃ t, pendingBody.Runs s t 99 s.size ∧ t.heap = g ∧ saved t pendingEq = .nil ∧
      ∀ i, i ≠ pendingEq → saved t i = saved s i by
    obtain ⟨t,go,hp,nil,save⟩ := this
    exact ⟨t,end_pending cur go nil ((save _ (by decide)).trans cur.zero),hp,
      (save _ (by decide)).trans cur.ptr,save _ (by decide),nil,fun i _ _ e => save i e⟩
  rcases bar with rfl|⟨i,r,rfl,lk,tag⟩
  · obtain ⟨t,run,hp,nil,save⟩ := flushEnd_runs cur.pending own part
    have eq : s.reg (slot (arg 3)) = s.reg (slot (arg 9)) := cur.ptr.trans cur.zero.symm
    refine ⟨t,?_,hp,nil,save⟩
    unfold pendingBody
    exact (ifEq_true eq run).mono (by decide) (max_le le_rfl le_rfl)
  let u := s.put (port 0) (r 7)
  have bank : saved u = saved s := by funext j;exact Function.update_of_ne (apart _ _) ..
  have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
    rw [← reg_saved,← reg_saved,cur.ptr,cur.zero];simp
  have miss : u.reg (port 0) ≠ u.reg (slot (arg 3)) := by
    rw [← reg_saved,bank,cur.ptr];simp [u,Store.put,tag]
  have same : u.reg (port 0) = u.reg (slot (arg 9)) := by
    rw [← reg_saved,bank,cur.zero];simp [u,Store.put,tag]
  obtain ⟨t,run,hp,nil,save⟩ := flushEnd_runs (s:=u) ((congrFun bank _).trans cur.pending) own part
  have one := rRead_runs s (slot (arg 3)) 7 (port 0) cur.ptr ((swapSplit part).read lk)
  have go := ifEq_false (P:=flushEnd) ne (Routine.seq_runs (port 27) one
    (ifEq_false (P:=discardCuts) miss (ifEq_true (Q:=inspectEnd) same run)))
  rw [bank] at save
  exact ⟨t,go.mono (by decide) (by change max s.size (max s.size (max s.size (max s.size s.size))) ≤ _;omega),
    hp,nil,save⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
