module
public import DCH.Unified.Merger.DisjointCoreCreate.ExitSeek
public import DCH.Unified.Merger.DisjointCoreCreate.OriginWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate.Back
open PointerMachine DCH.Merger Overlay DCH.Unified.JoinDelete
open DisjointCore Archive Anchors MergerBands.Gaps PerturbCmp
open TieBookWrapper (Mem Heap Split Micro)
open FingerTree24Mut (Step)
open scoped Classical

def facing (hi : Bool) : Micro := .read 1 (if hi then 3 else 1) 1

def selectedBound (hi : Bool) : TieBookWrapper.Code :=
  .seq 8 ((facing hi).toRoutine 8) (.seq 8 seekExit
    (.seq 8 ((exitArgs hi).toRoutine 8) ((makeExitBound .established).toRoutine 9)))

variable {S T U : Finset Point} {G : Finset Shortcut} {p q a : Loc} {b : Option Loc}
    {t : Params} {m : MergerInit.Marker} {hi : Bool} {c : PointCertificate S T G}
    {s : Mem} {n : ℕ}

theorem facing_runs (hi : Bool) (record : Origins.Retained s.heap (s.reg 1) m) :
    ∃ u, ((facing hi).toRoutine 8).Runs s u 1 s.size ∧ u.heap = s.heap ∧
      u.reg 0 = s.reg 0 ∧ u.reg 2 = s.reg 2 ∧ u.reg 3 = s.reg 3 ∧
      column s.heap (u.reg 1) (if hi then m.left else m.right) := by
  obtain ⟨_,r,cur,lk,_,left,right⟩ := record.entry
  have ev : (facing hi).exec s = some (s.put 1 (r (if hi then 3 else 1))) := by
    simp [facing,Step.exec,cur,lk]
  refine ⟨_,(Step.sound _ _ ev).1,rfl,rfl,rfl,rfl,?_⟩
  cases hi
  · exact right
  exact left

/-- From a retained sweep entry to a permanent two-row boundary, including
the cache links for the exit and the complete geometric descriptor. -/
theorem selectedBound_runs (record : Origins.Retained s.heap (s.reg 1) m)
    (adj : Adjacent (upperVertices S) (p.eval t) (q.eval t))
    (origin : (endpoint hi p q).eval t = c.origin)
    (agree : MergerInit.Agrees U t m (.ofCertificate c))
    (col : (if hi then m.left else m.right) = exitColumn p q a b)
    (path : Reaches s.heap a (s.reg 0) n) (links : HitLink s.heap a b)
    (l : s.reg 2 = .ptr p.addr) (r : s.reg 3 = .ptr q.addr)
    (lp : cacheLink s.heap p) (rq : cacheLink s.heap q) :
    ∃ u d g, (selectedBound hi).Runs s u (28*n+89) (s.size+2) ∧
      Split u.heap g s.heap ∧ Bound (pointSpec hi p q (some a) b) d g ∧
      u.reg 0 = .ptr d.addr ∧ d.matches t hi (.selected c) := by
  obtain ⟨v,start,h,cur,vl,vr,read⟩ := facing_runs hi record
  rw [col,← h] at read
  obtain ⟨w,walk,k,wl,wr,hit,save⟩ :=
    seekExit_runs read (by rw [cur,h];exact path : Reaches v.heap a (v.reg 0) n)
  obtain ⟨y,args,e,o,i,j,x,z⟩ := exitArgs_runs (s:=w) hi
    (by rw [k,save];exact read : column w.heap (w.reg 1) (exitColumn p q a b))
    (by rw [k,h];exact links) hit (wl.trans (vl.trans l)) (wr.trans (vr.trans r))
  have heap := e.trans (k.trans h)
  have anchor : cacheLink y.heap (endpoint hi p q) := by
    rw [heap];cases hi
    · exact rq
    exact lp
  obtain ⟨u,i,j,g,run,sp,keys,ne,line,bound,ptr,own,_⟩ :=
    makeExitBound_runs (x:=some a) .established x z o i j anchor
      (by rw [heap];exact lp) (by rw [heap];exact rq)
  rw [ptr] at own
  rw [heap] at sp
  have sv : v.size = s.size := by rw [Store.size,h];rfl
  have sw : w.size = v.size := by rw [Store.size,k];rfl
  have sy : y.size = w.size := by rw [Store.size,e];rfl
  exact ⟨u,(pointSpec hi p q (some a) b).data i j,g,
    (Routine.seq_runs 8 start (Routine.seq_runs 8 walk (Routine.seq_runs 8 args run))).mono
      (by omega) (by omega),sp,⟨⟨_,_,rfl,keys,ne,line,bound⟩,own⟩,ptr,
    point_matches adj origin agree col i j⟩

end DCH.Unified.Merger.DisjointCoreCreate.Back
