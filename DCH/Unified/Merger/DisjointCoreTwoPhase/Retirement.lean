module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CleanupCursor
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DCH.Unified.JoinDelete (rCopy rCopy_runs)
open FingerTree24Mut (Step)
open GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack
namespace Cleanup

def setup : Step R_tp 10 := .seqList [
  .copy (slot (cell 29)) (port 0),.copy (slot (Emit.source 3)) (slot (cell 34))]

def reclaim : Machine := .seq (port 27) (setup.toRoutine (port 27))
  (.seq (port 27) routine (.seq (port 27) (rCopy (slot (cell 34)) (port 0)) emitEventsRoutine))

structure Retired (s : State) (frame : Heap) (m : ℕ) : Prop where
  rows : ∃ h, Split s.heap h frame ∧ retired.owns (saved s (cell 29)) h ∧ h.keys.card = m

theorem setup_runs (s : State) :
    ∃ t, (setup.toRoutine (port 27)).Runs s t 3 s.size ∧ t.heap = s.heap ∧
      t.reg (port 0) = saved s (cell 29) ∧ saved t (cell 34) = saved s (Emit.source 3) ∧
      saved t (cell 33) = saved s (cell 33) := by
  let t := (s.put (port 0) (saved s (cell 29))).put (slot (cell 34)) (saved s (Emit.source 3))
  have ne {i j : Fin R_core} (d : i.val ≠ j.val) : slot i ≠ slot j :=
    fun eq => d (Nat.add_left_cancel (congrArg Fin.val eq))
  have ev : setup.exec s = some t := by
    simp (disch := first | exact apart _ _ | apply ne; decide) only
      [setup,Step.seqList,Step.exec,Store.put,Option.bind_some,Function.update_of_ne,t]
    rfl
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_⟩
  change t.reg (port 0) = _ ∧
    t.reg (slot (cell 34)) = _ ∧ t.reg (slot (cell 33)) = _
  simp (disch := first | exact (apart _ _).symm | exact apart _ _ | apply ne; decide) only
    [t,Store.put,Function.update_self,Function.update_of_ne]
  exact ⟨trivial,trivial,rfl⟩

variable {s : State} {frame phy : Heap} {m : ℕ} {xs : List Event}
    {pool : Finset Point} {es : Entries} {I J : Inputs} {K G : Finset Point}
    {q : Point} {side flip : Bool} {L : List Point}

structure Pending (s : State) (frame phy : Heap) (m : ℕ) (pool : Finset Point) (es : Entries)
    (xs : List Event) (I J : Inputs) (K G : Finset Point) : Prop where
  garbage : Retired s frame m
  cur : saved s (Emit.source 3) = headE xs
  src : LocalSearch.Stream frame phy pool es xs
  nd : (xs.map Event.slot).Nodup
  geom : ∀ᶠ τ in levels, Emit.Occurrences xs τ (painted τ I K) (painted τ J G)

def reclaimCost (m raw : ℕ) := clock m + 16*raw + 14

theorem reclaim_runs (edit : PerturbedEdit I K side q L J G flip)
    (pre : Pending s frame phy m pool es xs I J K G) :
    let ys := Emit.collect xs []
    ∃ t, reclaim.Runs s t (reclaimCost m xs.length) s.size ∧
      (low t).reg 0 = headE ys ∧ LocalSearch.Stream t.heap phy pool es ys ∧
      (ys.map Event.slot).Nodup ∧ t.size + xs.length + m = s.size + ys.length ∧
      (∀ i ∉ xs.map Event.slot, t.heap.lookup i = frame.lookup i) ∧
      (∀ᶠ τ in levels, ScheduleAt ys τ (painted τ I K) (painted τ J G)) ∧
      ys.length ≤ 2*L.length+12 ∧ saved t (cell 33) = saved s (cell 33) := by
  intro ys
  obtain ⟨u,one,hp,cur,c,dir⟩ := setup_runs s
  obtain ⟨h,part,garbage,rfl⟩ := pre.garbage.rows
  obtain ⟨v,two,heap,sz,keep,dk⟩ := routine_keep (s:=u) (hp.symm ▸ part)
    (by rw [cur];exact garbage)
  let r := v.put (port 0) (saved v (cell 34))
  have three := rCopy_runs v (slot (cell 34)) (port 0)
  have head : (low r).reg 0 = headE xs := by
    change r.reg (port 0) = _
    rw [show r.reg (port 0) = saved v (cell 34) by simp [r,Store.put],keep,c,pre.cur]
  obtain ⟨t,four,bank,pos,seq,uniq,size,frame_,sched,lim⟩ :=
    emitEventsRoutine_runs edit head (by change LocalSearch.Stream v.heap _ _ _ _;rw [heap];exact pre.src)
      pre.nd pre.geom
  have sz₁ : u.size = s.size := congrArg (fun h : Heap => h.keys.card) hp
  have sz₂ : r.size = v.size := rfl
  refine ⟨t,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two
    (Routine.seq_runs (port 27) three four))).mono (by unfold reclaimCost;omega) (by omega),
    pos,seq,uniq,by unfold ys;omega,?_,sched,lim,?_⟩
  · rw [← heap];exact frame_
  rw [bank,← dir,← dk]
  exact Function.update_of_ne (apart (cell 33) 0) (saved v (cell 34)) v.reg

end Cleanup

end DCH.Unified.Merger.DisjointCoreTwoPhase
