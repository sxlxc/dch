module
public import DCH.Unified.Merger.TwoPhaseEngine.ZoneTest
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedLane
import Mathlib.Tactic

/-! Scan just the contiguous patch between the two surviving endpoints.
Only the locator links and the first three cache fields are needed by
the comparisons. A tie advances to the next vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Zone
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row)
open PerturbCmp ColumnRay SymbolicApply FingerTree24Mut
open scoped Classical

variable {s : State} {q : Exact.Query} {h : Heap} {prev lo hi v : Loc}
  {wall b : Bool} {τ : Params} {z : Point} {data : Data} {pre post inner : List Loc}


def patchBegin : Step R_tp 10 := .seqList [
  .copy (high 12) (high 13), .copy (high 12) (port 14)]

def patchNext : Step R_tp 10 := .seqList [
  .copy (high 13) (high 12), .read (high 13) 6 (high 13),
  .read (high 13) 1 (high 13), .read (high 13) 2 (high 13)]

def patchBody (wall : Bool) : Machine :=
  .seq (port 27) (patchNext.toRoutine (port 27)) (test false wall 13)

def patchLoop (wall : Bool) : Machine :=
  repeatWhileNeq (port 14) (high 15) (port 27) (patchBody wall)

def patchWalk (wall : Bool) : Machine :=
  .seq (port 27) (patchBegin.toRoutine (port 27)) (patchLoop wall)

def patchWalkFee (wall : Bool) (n : ℕ) := (cost false wall + 10) * (1 + n) + 5

private theorem patchBegin_runs (a : Loaded s h q lo hi) :
    ∃ t, (patchBegin.toRoutine (port 27)).Runs s t 3 s.size ∧ t.heap = s.heap ∧
      Loaded t h q lo lo ∧ (low t).reg 14 ≠ .nil := by
  let t := (s.put (high 13) (.ptr lo.cache)).put (port 14) (.ptr lo.cache)
  have ptr : s.reg (high 12) = .ptr lo.cache := a.west
  have run : patchBegin.exec s = some t := by
    simp (disch := apply Fusion.slots_ne; decide)
      [patchBegin,Step.seqList,Step.exec,t,Store.put,high,show s.reg (slot (laneReg 12)) = _ from ptr]
  refine ⟨_,(Step.sound _ _ run).1,rfl,?_,by change Word.ptr lo.cache ≠ .nil; simp⟩
  refine ⟨?_,?_,?_,a.left,a.left,?_,a.ready⟩
  all_goals
    simp (disch := first | apply Fusion.slots_ne; decide | exact apart _ _)
      only [bankRegs,Fusion.reg_saved,Exact.Query.loaded,t,Store.put,high,
        Function.update_self,Function.update_of_ne]
  · exact a.west
  · exact a.zero
  exact a.args

private theorem patchBody_runs (a : Loaded s h q prev lo)
    (sub : CertRefine.Seed.Contains h s.heap)
    (geo : if wall then q.c.eval τ = z else Exact.Intersection q τ z)
    (live : PinnedLane data h b) (cut : data.lane b = pre ++ lo :: v :: post)
    (link : ∃ row, h.lookup lo.cache = some row ∧ row 6 = .ptr lo.addr)
    (sign : Exact.XSign wall q τ v) :
    ∃ t, (patchBody wall).Runs s t (cost false wall + 8) s.size ∧ t.heap = s.heap ∧
      Loaded t h q lo v ∧ ((low t).reg 14 ≠ .nil ↔ (v.eval τ).1 ≤ z.1) := by
  obtain ⟨_,ca,ptr⟩ := link
  obtain ⟨_,lk,next,_⟩ := live.links _ _ _ cut
  change _ = Word.ptr v.addr at next
  obtain ⟨_,rd,_,cache,_⟩ := live.links (pre ++ [lo]) v post (by simpa using cut)
  have current : s.reg (high 13) = .ptr lo.cache := a.east
  let u := (((s.put (high 12) (.ptr lo.cache)).put (high 13) (.ptr lo.addr)).put
    (high 13) (.ptr v.addr)).put (high 13) (.ptr v.cache)
  have run : patchNext.exec s = some u := by
    simp (disch := apply Fusion.slots_ne; decide) [patchNext,Step.seqList,Step.exec,u,Store.put,
      high,show s.reg (slot (laneReg 13)) = _ from current,sub _ _ ca,ptr,sub _ _ lk,next,sub _ _ rd,cache]
  have input : Loaded u h q lo v := by
    refine ⟨?_,?_,?_,a.right,live.caches _ (by simp [cut]),?_,a.ready⟩
    all_goals
      simp (disch := apply Fusion.slots_ne; decide)
        only [bankRegs,Fusion.reg_saved,Exact.Query.loaded,u,Store.put,high,
          Function.update_self,Function.update_of_ne]
    · exact a.zero
    exact a.args
  obtain ⟨t,go,k,bit⟩ := test_runs false wall 13 input.east input.right input.args input.ready sub
  have out : compare false wall q v = true ↔ (v.eval τ).1 ≤ z.1 := compare_iff geo sign
  exact ⟨_,(Routine.seq_runs (port 27) (Step.sound _ _ run).1 go).mono
    (by change 7 + 1 + _ ≤ _; omega) (max_le le_rfl le_rfl),k.heap,
    ⟨(congrFun k.bank 12).trans input.west,(congrFun k.bank 13).trans input.east,
      (congrFun k.bank 15).trans input.zero,input.left,input.right,
      Exact.Query.keep input.args k.bank,input.ready⟩,by simp [bit,Shadow.bit,←out]⟩

private theorem patchLoop_runs {vs : List Loc} (a : Loaded s h q prev lo)
    (sub : CertRefine.Seed.Contains h s.heap)
    (geo : if wall then q.c.eval τ = z else Exact.Intersection q τ z)
    (start : (low s).reg 14 ≠ .nil)
    (left : (lo.eval τ).1 ≤ z.1) (right : ∃ v ∈ vs, z.1 < (v.eval τ).1)
    (live : PinnedLane data h b) (cut : data.lane b = pre ++ lo :: (vs ++ post))
    (links : ∀ u ∈ lo :: vs, ∃ row, h.lookup u.cache = some row ∧ row 6 = .ptr u.addr)
    (signs : ∀ u ∈ vs, Exact.XSign wall q τ u) :
    ∃ t l r, (patchLoop wall).Runs s t ((cost false wall + 10) * vs.length + 1) s.size ∧
      t.heap = s.heap ∧ Loaded t h q l r ∧
      (∃ front back, lo :: vs = front ++ l :: r :: back) ∧
      (l.eval τ).1 ≤ z.1 ∧ z.1 < (r.eval τ).1 := by
  induction vs generalizing s prev lo pre with
  | nil => simp at right
  | cons v vs ih =>
    have ne : s.reg (port 14) ≠ s.reg (high 15) := by
      rw [show s.reg (high 15) = .nil from a.zero]
      exact start
    obtain ⟨u,go,hp,load,bit⟩ := patchBody_runs a sub geo live
      (v:=v) (post:=vs ++ post) cut (links _ (by simp)) (signs _ (by simp))
    by_cases ahead : (v.eval τ).1 ≤ z.1
    · have stop : ∃ w ∈ vs, z.1 < (w.eval τ).1 := by
        obtain ⟨w,mem,gt⟩ := right
        rcases List.mem_cons.mp mem with rfl | m
        · exact (gt.not_ge ahead).elim
        exact ⟨w,m,gt⟩
      obtain ⟨t,l,r,run,ht,out,⟨xs,ys,adj⟩,br⟩ := ih load
        (by rw [hp]; exact sub) (bit.mpr ahead) ahead stop (pre:=pre ++ [lo])
        (by simpa using cut) (fun w m => links w (by simp [m]))
        (fun w m => signs w (by simp [m]))
      exact ⟨_,_,_,(whileNeq_step ne go run).mono (by rw [List.length_cons,Nat.mul_succ]; omega)
        (by simp [Store.size,hp]),ht.trans hp,out,⟨lo :: xs,ys,congrArg (lo :: ·) adj⟩,br⟩
    have eq : u.reg (port 14) = u.reg (high 15) := by
      rw [show u.reg (high 15) = .nil from load.zero]
      exact not_ne_iff.mp (mt bit.mp ahead)
    exact ⟨_,_,_,(whileNeq_step ne go (whileNeq_done eq)).mono
      (by rw [List.length_cons,Nat.mul_succ]; omega)
      (by simp [Store.size,hp]),hp,load,⟨[],vs,rfl⟩,left,lt_of_not_ge ahead⟩

/-- Starting with a strictly interior column, return two adjacent cache
addresses bracketing it. The heap and query arguments are unchanged. -/
theorem patchWalk_runs (a : Loaded s h q lo hi) (sub : CertRefine.Seed.Contains h s.heap)
    (geo : if wall then q.c.eval τ = z else Exact.Intersection q τ z)
    (inside : ¬ Outside lo hi τ z)
    (live : PinnedLane data h b) (cut : data.lane b = pre ++ lo :: (inner ++ hi :: post))
    (links : ∀ u ∈ lo :: (inner ++ [hi]), ∃ row, h.lookup u.cache = some row ∧ row 6 = .ptr u.addr)
    (signs : ∀ u ∈ lo :: (inner ++ [hi]), Exact.XSign wall q τ u) :
    ∃ t l r, (patchWalk wall).Runs s t (patchWalkFee wall inner.length) s.size ∧
      t.heap = s.heap ∧ Loaded t h q l r ∧
      (∃ front back, lo :: (inner ++ [hi]) = front ++ l :: r :: back) ∧
      (l.eval τ).1 ≤ z.1 ∧ z.1 < (r.eval τ).1 := by
  obtain ⟨u,go,hp,load,start⟩ := patchBegin_runs a
  obtain ⟨t,l,r,run,ht,out⟩ := patchLoop_runs (vs:=inner ++ [hi]) load
    (by rw [hp]; exact sub) geo start (lt_of_not_ge fun le => inside (.inl le)).le
    ⟨hi,by simp,lt_of_not_ge fun le => inside (.inr le)⟩ live
    (pre:=pre) (post:=post) (by simpa using cut) links (fun w m => signs w (by simp [m]))
  exact ⟨_,_,_,(Routine.seq_runs (port 27) go run).mono
    (by simp [patchWalkFee,Nat.add_comm 1 inner.length]; omega)
    (by simp [Store.size,hp]),ht.trans hp,out⟩

end DCH.Unified.Merger.TwoPhaseEngine.Zone
