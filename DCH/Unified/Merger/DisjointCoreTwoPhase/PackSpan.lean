module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackTape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open FingerTree24Mut (Step)
open scoped Classical

/-- Descriptor links used by readSpan. No span or job row occurs in this frame. -/
structure SpanSource (f : Heap) (z : SiteData) (r : ReverseSpan) : Prop where
  low : f.lookup z.lo.addr = some (boundRow z.lo)
  high : f.lookup z.hi.addr = some (boundRow z.hi)
  links : ∃ a b : Line, z.lo.line = some a ∧ z.hi.line = some b ∧
    f.lookup a.addr = some (lineRow a) ∧ f.lookup b.addr = some (lineRow b) ∧
    f.lookup a.a.cache = some (cached a.a) ∧ f.lookup a.b.cache = some (cached a.b) ∧
    f.lookup b.a.cache = some (cached b.a) ∧
    (∃ i j x y, a.b.incident = some i ∧ b.a.incident = some j ∧
      f.lookup i = some x ∧ f.lookup j = some y ∧ x 2 = .ptr r.lo.addr ∧ y 3 = .ptr r.hi.addr) ∧
    r.first = .ptr b.a.addr ∧ r.stop = .ptr a.a.addr
  left : r.startL = .ptr z.lo.vertex.addr
  right : r.startR = .ptr z.hi.vertex.addr

variable {s : State} {f g : Heap} {z : SiteData} {r : ReverseSpan} {p w : Word}

theorem SpanSource.mono (a : SpanSource f z r) (sub : Seed.Contains f g) : SpanSource g z r := by
  obtain ⟨l,h,lo,hi,e,d,u,v,t,⟨i,j,x,y,b,c,m,n,k,q⟩,ends⟩ := a.links
  exact ⟨sub _ _ a.low,sub _ _ a.high,⟨l,h,lo,hi,sub _ _ e,sub _ _ d,sub _ _ u,
    sub _ _ v,sub _ _ t,⟨i,j,x,y,b,c,sub _ _ m,sub _ _ n,k,q⟩,ends⟩,a.left,a.right⟩

theorem readSpan_runs (src : SpanSource f z r) (sub : Seed.Contains f s.heap)
    (pos : saved s (arg 3) = .ptr z.addr) (hd : s.heap.lookup z.addr = some (siteRow z p w))
    (sorted : (Candidate.keys r.vs).Pairwise (· < ·))
    (seg : Candidate.Segment f r.stop r.first r.vs.reverse) :
    ∃ t, (readSpan.toRoutine (port 27)).Runs s t 29 s.size ∧ t.heap = s.heap ∧
      r.Loaded t f ∧ saved t (arg 3) = saved s (arg 3) ∧ saved t (arg 9) = saved s (arg 9) ∧
      ∀ k : Fin R_core, 10 ≤ k.val → saved t k = saved s k := by
  obtain ⟨l,h,lo,hi,e,d,u,v,t,⟨i,j,x,y,b,c,m,n,k,q⟩,first,stop⟩ := src.links
  let a := (((s.put (port 0) (.ptr z.lo.addr)).put (port 1) (.ptr z.hi.addr)).put
    (port 2) (.ptr l.addr)).put (port 3) (.ptr h.addr)
  let g := (((a.put (port 4) (.ptr l.a.cache)).put (port 5) (.ptr l.b.cache)).put
    (port 6) (.ptr h.a.cache)).put (port 7) (.ptr i)
  let o := ((g.put (port 8) (.ptr j)).put (slot (arg 0)) (.ptr r.lo.addr)).put
    (slot (arg 1)) (.ptr r.hi.addr)
  let out := (((o.put (slot (arg 5)) r.first).put (slot (arg 6)) r.stop).put
    (slot (arg 2)) r.startL).put (slot (arg 4)) r.startR
  rw [reg_saved] at pos
  have ev : readSpan.exec s = some out := by
    simp +decide [readSpan,Step.seqList,Step.exec,Store.put,pos,hd,sub _ _ src.low,sub _ _ src.high,
      sub _ _ e,sub _ _ d,sub _ _ u,sub _ _ v,sub _ _ t,sub _ _ m,sub _ _ n,
      siteRow,boundRow,lineRow,cached,cacheRow,lo,hi,b,c,DCH.Unified.JoinDelete.optPtr,
      k,q,first,stop,src.left,src.right,out,o,g,a]
  refine ⟨out,(Step.sound _ _ ev).1,rfl,⟨?_,?_,?_,?_,?_,?_,sorted,seg⟩,?_,?_,?_⟩
  case refine_9 =>
    intro i hi
    simp (disch := first | exact apart _ _ | apply slots_ne; simp only [arg,Fin.val_castLE];omega)
      only [out,o,g,a,Store.put,reg_saved,Function.update_of_ne]
  all_goals simp (disch := first | exact apart _ _ | apply slots_ne; decide) only
    [out,o,g,a,Store.put,reg_saved,Function.update_self,Function.update_of_ne]

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
