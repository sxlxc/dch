module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedJobs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


namespace Second.Pinned
open Fusion CertRefine DCH.Unified.JoinDelete
open FingerTree24Mut (Step)

variable {S T : Finset Point} {D : Finset Shortcut} {tab : CandidateTable T}
    {x : Data} {side : Bool} {τ : Params} {f g h : Heap} {w : Word}
    {blocks : List (HeldSegment S D tab)} {s : State} {j : BandJob} {block : HeldSegment S D tab}

open Candidate

theorem fromBounds_runs (data : Ready j s.heap x side τ block)
    (lp : saved s (arg 0) = .ptr j.lo.addr) (rp : saved s (arg 1) = .ptr j.hi.addr) :
    ∃ t z w, (fromBounds side).Runs s t w (s.size+2*z.inner.length+3) ∧
      t.reg (port 1) = .ptr z.addr ∧ saved t = saved s ∧
      t.heap = (z.storage ∪ s.heap).insert z.addr (workRow z s) ∧
      z.storage.Disjoint s.heap ∧ z.addr ∉ z.storage ∪ s.heap ∧
      z = header (!side) z.addr j.lo j.hi z.inner z.handle z.splitterPhi z.storage ∧
      CandidateModels side τ block z ∧ z.inner.Sublist (x.lane (!side)) ∧
      w + siteReserve z ≤ (treeRate+17)*(1+z.inner.length) + 24 := by
  obtain ⟨row,vs,lk,path,points,sub,order⟩ := data.source
  have lr := data.lr
  have rr := data.rr
  let u := ((s.put (port 0) (.ptr j.lo.vertex.addr)).put (port 1) (row 3)).put
    (port 0) (.ptr j.hi.vertex.addr)
  have first : (Candidate.interval.toRoutine (port 27)).Runs s u 5 s.size := by
    rw [reg_saved] at lp rp
    apply (Step.sound _ _ ?_).1
    simp +decide [Candidate.interval,Step.seqList,Step.exec,lp,rp,lr,rr,boundRow,lk,Store.put,u]
  have bank : saved u = saved s := by
    funext i
    simp only [u,reg_saved,Store.put,Function.update_of_ne (apart _ _)]
  have seg : Candidate.Segment u.heap ((low u).reg 1) ((low u).reg 0) vs.reverse := by
    simp +decide [reg_low,u,Store.put];exact path
  obtain ⟨t,z,w,go,ptr,save,hp,sep,off,i,j,k,cl,pol,shape,tree,fee⟩ :=
    candidateRoutine_runs (!side) (by rw [bank,lp]) (by rw [bank,rp]) seg order
  have same : workRow z u = workRow z s := by unfold workRow;rw [bank]
  rw [same] at hp
  refine ⟨t,z,_,(Routine.seq_runs (port 27) first go).mono le_rfl ?_,ptr,save.trans bank,hp,
    sep,off,by rw [k];exact shape,⟨by rw [i];exact data.left,by rw [j];exact data.right,by rw [k];exact points,cl,pol,tree⟩,by rw [k];exact sub,?_⟩
  · rw [k];exact max_le (by omega) le_rfl
  rw [k];omega

end Second.Pinned
end DCH.Unified.Merger.TwoPhaseEngine
