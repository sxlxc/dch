module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Join
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Item Step)
open SplitterIO (Entries)
open Candidate Fusion

theorem Candidate.Segment.mono {f g : Heap} {cur stop vs} (seg : Segment f stop cur vs)
    (inc : Seed.Contains f g) : Segment g stop cur vs := by
  induction seg with
  | done => exact .done
  | step ne lk prev point data _ ih =>
    obtain ⟨r,rd,k⟩ := data
    exact .step ne (inc _ _ lk) prev point ⟨r,inc _ _ rd,k⟩ ih

namespace Fusion

def launch : Step R_tp 10 := .seqList [
  .copy (port 0) (slot (arg 7)),.copy (slot (arg 5)) (port 0),.copy (slot (arg 6)) (port 1)]

theorem launch_runs (s : State) :
    ∃ u, (launch.toRoutine (port 27)).Runs s u 5 s.size ∧ u.heap = s.heap ∧
      saved u (arg 7) = s.reg (port 0) ∧
      (∀ j, j ≠ arg 7 → saved u j = saved s j) ∧
      (low u).reg 0 = saved s (arg 5) ∧ (low u).reg 1 = saved s (arg 6) := by
  let u := ((s.put (slot (arg 7)) (s.reg (port 0))).put (port 0)
    (saved s (arg 5))).put (port 1) (saved s (arg 6))
  have ne {i j} (n : i ≠ j) : slot i ≠ slot j :=
    fun e => n (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  have ev : launch.exec s = some u := by
    simp +decide [launch,Step.seqList,Step.exec,Store.put,u,ne]
    rfl
  refine ⟨u,(Step.sound _ _ ev).1,rfl,?_,?_,?_⟩
  · change u.reg (slot (arg 7)) = _
    simp [u,Store.put,apart]
  · intro j hj
    change u.reg (slot j) = _
    simp [u,Store.put,apart,ne hj];rfl
  change u.reg (port 0) = _ ∧ u.reg (port 1) = _
  simp +decide [u,Store.put]

end Fusion

/-- Fuse one pair of open fragments, save the joined handle in slot 7,
and enqueue the candidate tree for the reverse interval in slots 5 and 6. -/
def fuseRoutine (side : Bool) : Machine := .seq (port 27) joinRoutine
    (.seq (port 27) (launch.toRoutine (port 27)) (candidateRoutine (!side)))

theorem fuseRoutine_runs (side : Bool) {s : State} {xs ys : Entries} {p q : ℕ} {a b g f : Heap}
    {mid : List Item} {vs : List Loc} {lo hi : BoundRec}
    (pair : Pair (low s) xs ys p q a b g f mid)
    (left : saved s (arg 0) = .ptr lo.addr) (right : saved s (arg 1) = .ptr hi.addr)
    (seg : Segment f (saved s (arg 6)) (saved s (arg 5)) vs.reverse)
    (ord : (keys vs).Pairwise (· < ·)) :
    ∃ t h j z w, (fuseRoutine side).Runs s t w (s.size+45+2*vs.length) ∧
      fastSplitter.closed (saved t (arg 7)) _ (SplitterIO.joined xs (Splitter.values mid) ys) j h ∧
      t.reg (port 1) = .ptr z.addr ∧ (∀ i, i ≠ arg 7 → saved t i = saved s i) ∧
      t.heap = (z.storage ∪ (h ∪ f)).insert z.addr (workRow z s) ∧ h.Disjoint f ∧
      z.storage.Disjoint (h ∪ f) ∧ z.addr ∉ z.storage ∪ (h ∪ f) ∧
      z.lo = lo ∧ z.hi = hi ∧ z.inner = vs ∧ z.closed ∧ z.polarity = !side ∧
      z = Candidate.header (!side) z.addr lo hi vs z.handle z.splitterPhi z.storage ∧
      fastSplitter.closed z.handle z.entries (SplitterIO.allBoth _) z.splitterPhi z.storage ∧
      w + (rate_sp*j + I_walk*(xs ++ Splitter.values mid ++ ys).length) + siteReserve z ≤
        walkReserve xs p + walkReserve ys q + joinRate*(1+mid.length) +
          (treeRate+17)*(1+vs.length) + 25 := by
  obtain ⟨u,j,h,k,one,keep,sp,joined,fee⟩ := joinRoutine_runs pair
  obtain ⟨v,two,hp,root,bank,c,d⟩ := launch_runs u
  rw [keep] at bank c d
  have path : Segment v.heap ((low v).reg 1) ((low v).reg 0) vs.reverse := by
    rw [hp,sp.eq,d,c]
    exact seg.mono fun _ _ lk => TieBookWrapper.rightRead sp.sep lk
  obtain ⟨t,z,m,three,ptr,sv,heap,dis,fr,post,rest,inner,cl,pol,shape,tree,pay⟩ :=
    candidateRoutine_runs (!side) ((bank _ (by decide)).trans left)
      ((bank _ (by decide)).trans right) path ord
  have row : workRow z v = workRow z s := by
    unfold workRow
    rw [bank _ (by decide : arg 2 ≠ arg 7),bank _ (by decide : arg 3 ≠ arg 7),
      bank _ (by decide : arg 4 ≠ arg 7)]
  rw [row] at heap
  rw [hp,sp.eq] at heap dis fr
  have := one.output_size
  have := two.output_size
  exact ⟨t,h,j,z,_,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two three)).mono
    le_rfl (by omega),by rw [sv,root];exact joined,ptr,by rw [sv];exact bank,
    heap,sp.sep,dis,fr,post,rest,inner,cl,pol,shape,tree,by omega⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
