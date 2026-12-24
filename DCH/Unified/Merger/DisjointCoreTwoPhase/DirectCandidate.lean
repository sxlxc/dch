module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EqualityInterval
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Candidate
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open FingerTree24Mut (Step)
open PerturbCmp Fusion
open scoped Classical

variable {s : State} {x : Data} {side : Bool} {τ : Params} {S T : Finset Point}
    {D : Finset Shortcut} {tab : CandidateTable T} {block : HeldSegment S D tab}
    {l r : BoundRec} {a b : Word}

/-- Build straight from the live lane. The geometric interval determines
the entire payload, even when both equalities lie in the same edge. -/
theorem fromBounds_runs
    (live : Direct.Live x s.heap (!side)) (chain : ChainAt (x.lane (!side)) τ T)
    (left : l.matches τ false (.equality block.a)) (right : r.matches τ true (.equality block.b))
    (lo : l.vertex ∈ x.lane (!side)) (hi : r.vertex ∈ x.lane (!side))
    (width : block.a.point.1 ≤ block.b.point.1)
    (lp : saved s (arg 0) = .ptr l.addr) (rp : saved s (arg 1) = .ptr r.addr)
    (lr : s.heap.lookup l.addr = some (boundRow l a)) (rr : s.heap.lookup r.addr = some (boundRow r b))
    (order : ∀ vs : List Loc, vs.Sublist (x.lane (!side)) →
      vs.map (Loc.eval τ) = closedPart (UpperChain T) block.a.point.1 block.b.point.1 →
      (keys vs).Pairwise (· < ·)) :
    ∃ t z w, (fromBounds side).Runs s t w (s.size+2*z.inner.length+3) ∧
      t.reg (port 1) = .ptr z.addr ∧ saved t = saved s ∧
      t.heap = (z.storage ∪ s.heap).insert z.addr (workRow z s) ∧
      z.storage.Disjoint s.heap ∧ z.addr ∉ z.storage ∪ s.heap ∧
      z = header (!side) z.addr l r z.inner z.handle z.splitterPhi z.storage ∧
      CandidateModels side τ block z ∧
      w + siteReserve z ≤ (treeRate+17)*(1+z.inner.length) + 24 := by
  obtain ⟨row,vs,lk,path,points,sub⟩ := live.equality_interval (e:=block.a) (f:=block.b)
    chain left.2.1 right.2.1 lo hi width
  let u := ((s.put (port 0) (.ptr l.vertex.addr)).put (port 1) (row 3)).put
    (port 0) (.ptr r.vertex.addr)
  have first : (interval.toRoutine (port 27)).Runs s u 5 s.size := by
    rw [reg_saved] at lp rp
    apply (Step.sound _ _ ?_).1
    simp +decide [interval,Step.seqList,Step.exec,lp,rp,lr,rr,boundRow,lk,Store.put,u]
  have bank : saved u = saved s := by
    funext i
    simp only [u,reg_saved,Store.put,Function.update_of_ne (apart _ _)]
  have seg : Segment u.heap ((low u).reg 1) ((low u).reg 0) vs.reverse := by
    simp +decide [reg_low,u,Store.put];exact path
  obtain ⟨t,z,w,go,ptr,save,hp,sep,off,i,j,k,cl,pol,shape,tree,fee⟩ :=
    candidateRoutine_runs (!side) (by rw [bank,lp]) (by rw [bank,rp]) seg (order vs sub points)
  have same : workRow z u = workRow z s := by unfold workRow;rw [bank]
  rw [same] at hp
  refine ⟨t,z,_,(Routine.seq_runs (port 27) first go).mono le_rfl ?_,ptr,save.trans bank,hp,
    sep,off,by rw [k];exact shape,⟨by rw [i];exact left,by rw [j];exact right,by rw [k];exact points,cl,pol,tree⟩,?_⟩
  · rw [k];exact max_le (by omega) le_rfl
  rw [k];omega

theorem phaseTwo_flags (side : Bool) (s : State) (i : ℕ) (l r : BoundRec)
    (vs : List Loc) (handle : Word) (q : ℕ) (g : Heap) :
    let z := header (!side) i l r vs handle q g
    saved (candidates side s) (arg 1) = z.flags ∧
    saved (candidates side s) (arg 4) = {z with closed := false}.flags := by
  intro z
  simp (disch := apply slots_ne; decide) only [candidates,reg_saved,Store.put,
    Function.update_of_ne,Function.update_self]
  exact ⟨rfl,rfl⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Candidate
