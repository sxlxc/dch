module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Loop
public import DCH.Unified.Merger.ColumnRay.Lifetime
import Mathlib.Tactic

/-! The temporary search index visits only exposed locator columns. The temporary
numeric key is its insertion rank, so coincident input coordinates cause
no problem for the finger tree. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward.Build
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open TwoPhaseEngine ColumnRay PerturbCmp CertRefine
open scoped Classical

variable {s : Splitter.Mem} {xs : List Item} {p : ℕ} {h f : Rows}
  {x : Data} {sd : Bool} {pre vs post : List Loc} {a b : Loc} {τ : Params}


def stride : Splitter.Micro := .seqList [
  .copy 31 3,.copy 26 2,.read 31 7 4,
  .ifEq 4 27 (.read 31 1 31)
    (.seqList [.read 4 9 4,.read 4 6 4,.read 4 3 4,
      .ifEq 4 31 (.read 31 1 31) (.copy 4 31)])]
def endStep : Splitter.Micro := .seq (.copy 31 3) (.copy 26 2)
def appendOne (last : Bool) : Splitter.Code :=
  .seq 27 ((if last then endStep else stride).toRoutine 27) Splitter.extendRightRoutine
def collect : Splitter.Code := repeatWhileNeq 31 30 27 (appendOne false)
def build : Splitter.Code :=
  .seq 27 (Splitter.buildInit.toRoutine 27) (.seq 27 collect (appendOne true))

def ForwardEdge (f : Rows) (a b : Loc) :=
  ∃ row, f.lookup a.addr = some row ∧
    ((row 7 = .nil ∧ row 1 = .ptr b.addr) ∨
      ∃ i cut p cache j guard k, row 7 = .ptr i ∧ f.lookup i = some cut ∧
        cut 9 = .ptr p ∧ f.lookup p = some cache ∧ cache 6 = .ptr j ∧
        f.lookup j = some guard ∧ guard 3 = .ptr k ∧
        ((k = a.addr ∧ row 1 = .ptr b.addr) ∨ (k ≠ a.addr ∧ k = b.addr)))

theorem ForwardEdge.mono {g : Rows} (edge : ForwardEdge f a b) (inc : Seed.Contains f g) :
    ForwardEdge g a b := by
  obtain ⟨_,rd,dir|⟨_,_,_,_,_,_,_,mark,c,n,r,l,q,t,way⟩⟩ := edge
  · exact ⟨_,inc _ _ rd,.inl dir⟩
  exact ⟨_,inc _ _ rd,.inr ⟨_,_,_,_,_,_,_,mark,inc _ _ c,n,inc _ _ r,l,inc _ _ q,t,way⟩⟩

def Route (f : Rows) (vs : List Loc) :=
  (vs.map Loc.addr).Nodup ∧ ∀ a b pre post, vs = pre ++ a :: b :: post → ForwardEdge f a b

def Increasing (xs : List Item) := ∀ i ∈ xs, Item.key i < xs.length

theorem stride_runs (rep : Splitter.OpenTreeRep s xs p h f)
    (ptr : s.reg 31 = .ptr a.addr) (edge : ForwardEdge f a b) :
    ∃ t, (stride.toRoutine 27).Runs s t 15 s.size ∧ Splitter.OpenTreeRep t xs p h f ∧
      t.reg 31 = .ptr b.addr ∧ t.reg 30 = s.reg 30 ∧
      t.reg 2 = .scalar xs.length ∧ t.reg 3 = .ptr a.addr := by
  obtain ⟨ra,rd,edge⟩ := edge
  have inc : Seed.Contains f s.heap := by
    intro i r eq
    rw [rep.heap,Finmap.lookup_union_right (fun m => rep.disj _ m (Finmap.mem_of_lookup_eq_some eq)),eq]
  let out (w : Word) := (((s.put 3 (.ptr a.addr)).put 2 (.scalar xs.length)).put 4 w).put 31 (.ptr b.addr)
  have step : ∃ w, stride.exec s = some (out w) := by
    rcases edge with ⟨clear,ln⟩|⟨_,_,_,_,_,_,k,mark,c,p,r,h',q,t,way⟩
    · exact ⟨.nil,by simp +decide [stride,Step.exec,Step.seqList,out,Store.put,ptr,rep.count,
        inc _ _ rd,clear,ln,rep.null]⟩
    refine ⟨.ptr k,?_⟩
    rcases way with ⟨rfl,ln⟩|⟨ne,rfl⟩
    · simp +decide [stride,Step.exec,Step.seqList,out,Store.put,ptr,rep.count,rep.null,
        inc _ _ rd,mark,inc _ _ c,p,inc _ _ r,h',inc _ _ q,t,ln]
    simp +decide [stride,Step.exec,Step.seqList,out,Store.put,ptr,rep.count,rep.null,
      inc _ _ rd,mark,inc _ _ c,p,inc _ _ r,h',inc _ _ q,t,ne]
  obtain ⟨_,step⟩ := step
  exact ⟨_,(Step.sound _ _ step).1,
    ⟨rep.shape,rep.heap,rep.disj,rep.left,rep.right,rep.count,rep.null,rep.unit⟩,
    rfl,rfl,rfl,rfl⟩

theorem appendOne_runs (rep : Splitter.OpenTreeRep s xs p h f) (ord : Increasing xs)
    (ptr : s.reg 31 = .ptr a.addr) {last : Bool} (step : last = false → ForwardEdge f a b) :
    ∃ t j q g k, (appendOne last).Runs s t k (f.keys.card+2*(xs.length+1)+1) ∧
      Splitter.OpenTreeRep t (xs ++ [⟨j,xs.length,.ptr a.addr⟩]) q g f ∧
      Increasing (xs ++ [⟨j,xs.length,.ptr a.addr⟩]) ∧
      (last = false → t.reg 31 = .ptr b.addr) ∧ t.reg 30 = s.reg 30 ∧
      k+C_pot_ins*q ≤ C_pot_ins*p+Splitter.extendCost+16 := by
  have fetch : ∃ u, ((if last then endStep else stride).toRoutine 27).Runs s u 15 s.size ∧
      Splitter.OpenTreeRep u xs p h f ∧ (last = false → u.reg 31 = .ptr b.addr) ∧
      u.reg 30 = s.reg 30 ∧ u.reg 2 = .scalar xs.length ∧ u.reg 3 = .ptr a.addr := by
    cases last
    · obtain ⟨u,go,r,cur,rest⟩ := stride_runs rep ptr (step rfl)
      exact ⟨u,go,r,fun _ => cur,rest⟩
    let u := (s.put 3 (.ptr a.addr)).put 2 (.scalar xs.length)
    have ex : endStep.exec s = some u := by
      simp +decide [endStep,Step.exec,Store.put,u,ptr,rep.count]
    exact ⟨u,(Step.sound _ _ ex).1.mono (by decide) le_rfl,
      ⟨rep.shape,rep.heap,rep.disj,rep.left,rep.right,rep.count,rep.null,rep.unit⟩,
      by simp,rfl,rfl,rfl⟩
  obtain ⟨u,one,mid,cur,stop,key,pay⟩ := fetch
  obtain ⟨t,j,q,g,k,go,out,keep,cost⟩ := Splitter.extendRightRoutine_runs mid key pay ord
  have := rep.size_le
  refine ⟨_,_,_,_,_,(Routine.seq_runs _ one go).mono le_rfl (by omega),out,?_,
    fun h => keep.1.trans (cur h),keep.2.trans stop,by omega⟩
  intro i m
  simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
  rcases List.mem_append.mp m with m|m
  · exact (ord _ m).trans (lt_add_one _)
  obtain rfl := List.mem_singleton.mp m
  exact lt_add_one _

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward.Build
