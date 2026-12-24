module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Build
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward.Build
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open TwoPhaseEngine ColumnRay PerturbCmp CertRefine
open scoped Classical

variable {s : Splitter.Mem} {xs : List Item} {p : ℕ} {h f : Rows}
  {x : Data} {sd : Bool} {pre vs post : List Loc} {a b : Loc} {τ : Params}


def first (pre : List Loc) (a : Loc) := (pre.head?.getD a)

def rate := Splitter.extendCost + 30

theorem collect_runs (rep : Splitter.OpenTreeRep s xs p h f) (ord : Increasing xs)
    (walk : Route f (pre ++ [a]))
    (ptr : s.reg 31 = .ptr (first pre a).addr) (stop : s.reg 30 = .ptr a.addr) :
    ∃ t ys q g k, collect.Runs s t k (f.keys.card+2*(xs.length+pre.length)+1) ∧
      Splitter.OpenTreeRep t ys q g f ∧ Increasing ys ∧ t.reg 31 = .ptr a.addr ∧
      ys.map Item.payload = xs.map Item.payload ++ pre.map (fun z => Word.ptr z.addr) ∧
      k+C_pot_ins*q ≤ C_pot_ins*p+(Splitter.extendCost+18)*pre.length+1 := by
  induction pre generalizing s xs h p with
  | nil =>
    change s.reg 31 = .ptr a.addr at ptr
    have := rep.size_le
    exact ⟨_,_,_,_,_,(whileNeq_done (body:=appendOne false) (g:=27) (ptr.trans stop.symm)).mono
      le_rfl (by simp;omega),rep,ord,ptr,by simp,by simp;omega⟩
  | cons v pre ih =>
    change s.reg 31 = .ptr v.addr at ptr
    obtain ⟨nd,path⟩ := walk
    rw [List.cons_append,List.map_cons,List.nodup_cons] at nd
    have ne : s.reg 31 ≠ s.reg 30 := by
      rw [ptr,stop]
      intro e
      exact nd.1 (by simp [Word.ptr.inj e])
    have edge : ForwardEdge f v (first pre a) := by
      cases pre with
      | nil => exact path _ _ [] [] rfl
      | cons b pre => exact path _ _ [] (pre ++ [a]) rfl
    obtain ⟨u,j,z,h',k,run,now,inc,cur,end_,cost⟩ :=
      appendOne_runs (last:=false) rep ord ptr (fun _ => edge)
    have rest : Route f (pre ++ [a]) := by
      refine ⟨nd.2,?_⟩
      intro c d l r eq
      exact path _ _ (v::l) r (by simp only [List.cons_append,eq])
    obtain ⟨t,ys,q,g,w,loop,out,sorted,final,e,bill⟩ :=
      ih now inc rest (cur rfl) (end_.trans stop)
    have := rep.size_le
    have := now.size_le
    refine ⟨_,_,_,_,_,(whileNeq_step ne run loop).mono le_rfl ?_,out,sorted,final,?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil] at *;omega
    · simpa using e
    rw [List.length_cons,Nat.mul_succ];omega

theorem build_runs (walk : Route s.heap (pre ++ [a]))
    (ptr : s.reg 31 = .ptr (first pre a).addr) (stop : s.reg 30 = .ptr a.addr) :
    ∃ t ys q g, build.Runs s t (rate*(1+pre.length)) (s.size+2*(1+pre.length)+1) ∧
      Splitter.OpenTreeRep t ys q g s.heap ∧ Exact.Labels ys (pre ++ [a]) := by
  let u := (((((s.put 0 .nil).put 24 .nil).put 25 .nil).put 26 (.scalar 0)).put 27 .nil).put 28 (.scalar 1)
  have init : (Splitter.buildInit.toRoutine 27).Runs s u 11 s.size :=
    (Step.sound _ _ (by simp [Splitter.buildInit,Step.seqList,Step.exec,u])).1
  have rep : Splitter.OpenTreeRep u [] 0 ∅ s.heap := by
    refine ⟨?_,by simp [u,Store.put],fun _ m _ => Finmap.notMem_empty m,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [u,Store.put,Splitter.firstPtr,Splitter.lastPtr,optPtr]
    exact .empty
  obtain ⟨v,ys,q,h,k,run,o,inc,end_,e,cost⟩ := collect_runs rep (by simp [Increasing]) walk ptr stop
  obtain ⟨t,j,r,g,m,last,stored,_,_,_,pay⟩ := appendOne_runs (last:=true) (b:=a) o inc end_ (by simp)
  have length := congrArg List.length e
  simp at length
  refine ⟨_,_,_,_,(Routine.seq_runs 27 init (Routine.seq_runs 27 run last)).mono ?_ ?_,stored,?_⟩
  · rw [rate,Nat.mul_add,Nat.add_mul _ 30 pre.length]
    rw [Nat.add_mul _ 18] at cost
    omega
  · unfold Store.size
    simp only [List.length_nil]
    omega
  simp [Exact.Labels,e]

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward.Build
