module
public import DCH.Unified.Merger.FingerTree24SplitJoin
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Intervals
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

def key (v : Loc) := v.point.pt.1
def columns (vs : List Loc) := vs.map fun v => (key v, Word.ptr v.addr)
def ColumnTree (root l r : Word) (vs : List Loc) := Rep root l r (columns vs)

def fetch : Splitter.Micro := .seqList [
  .copy 31 3, .read 31 2 2, .read 2 0 2, .read 31 1 31]
def push : Splitter.Code := .seq 27 (fetch.toRoutine 27) Splitter.extendRightRoutine
def collect : Splitter.Code := repeatWhileNeq 31 30 27 push
def build : Splitter.Code := .seq 27 (Splitter.buildInit.toRoutine 27) collect

variable {s : Splitter.Mem} {xs : List Item} {p : ℕ} {h f : Rows}
  {x : Data} {b : Bool} {pre vs post : List Loc}

theorem push_runs {v : Loc} (a : Splitter.OpenTreeRep s xs p h f)
    (live : Direct.Live x f b) (eq : x.lane b = pre ++ v :: vs)
    (ptr : s.reg 31 = .ptr v.addr) (ord : ∀ i ∈ xs, i.key < key v) :
    ∃ t j q g k, push.Runs s t k (f.keys.card + 2*(xs.length+1)+1) ∧
      Splitter.OpenTreeRep t (xs ++ [⟨j,key v,.ptr v.addr⟩]) q g f ∧
      t.reg 31 = Direct.first vs ∧ t.reg 30 = s.reg 30 ∧
      k + C_pot_ins*q ≤ C_pot_ins*p + Splitter.extendCost + 8 := by
  obtain ⟨row,rd,n,c,_⟩ := live.row eq
  have inc : ∀ i r, f.lookup i = some r → s.heap.lookup i = some r := by
    intro i r lk
    rw [a.heap,Finmap.lookup_union_right (fun m => a.disj _ m (Finmap.mem_of_lookup_eq_some lk)),lk]
  have ca := inc _ _ (live.cache v (by simp [eq]))
  have val : cached v 0 = .scalar (key v) := rfl
  let u := (((s.put 3 (.ptr v.addr)).put 2 (.ptr v.cache)).put 2 (.scalar (key v))).put 31 (Direct.first vs)
  have run : (fetch.toRoutine 27).Runs s u 7 s.size :=
    (Step.sound _ _ (by simp +decide [fetch,Step.seqList,Step.exec,u,Store.put,ptr,
      inc _ _ rd,n,c,ca,val])).1
  have ready : Splitter.OpenTreeRep u xs p h f :=
    ⟨a.shape,a.heap,a.disj,a.left,a.right,a.count,a.null,a.unit⟩
  obtain ⟨t,j,q,g,k,go,out,keep,cost⟩ := Splitter.extendRightRoutine_runs ready rfl rfl ord
  have := a.size_le
  exact ⟨_,_,_,_,_,(Routine.seq_runs 27 run go).mono le_rfl (by omega),out,
    keep.1,keep.2,by omega⟩

theorem collect_runs (a : Splitter.OpenTreeRep s xs p h f)
    (live : Direct.Live x f b) (eq : x.lane b = pre ++ vs ++ post)
    (ptr : s.reg 31 = Direct.first (vs ++ post)) (stop : s.reg 30 = Direct.first post)
    (ord : (xs.map Item.key ++ vs.map key).Pairwise (· < ·)) :
    ∃ t ys q g k, collect.Runs s t k (f.keys.card+2*(xs.length+vs.length)+1) ∧
      Splitter.OpenTreeRep t ys q g f ∧ entries ys = entries xs ++ columns vs ∧
      k+C_pot_ins*q ≤ C_pot_ins*p+(Splitter.extendCost+10)*vs.length+1 := by
  induction vs generalizing pre s xs p h with
  | nil =>
    have := a.size_le
    exact ⟨_,_,_,_,_,(whileNeq_done (body:=push) (g:=27) (ptr.trans stop.symm)).mono
      le_rfl (by simp;omega),a,by simp [columns],by simp;omega⟩
  | cons v vs ih =>
    have lt : ∀ i ∈ xs, i.key < key v :=
      fun i m => (List.pairwise_append.mp ord).2.2 _ (List.mem_map_of_mem m) _ (by simp)
    have ne : s.reg 31 ≠ s.reg 30 := by
      rw [ptr,stop]
      have path := live.forward eq
      intro same
      rw [same] at path
      have := path.unique_length .done
      simp [Direct.points] at this
    obtain ⟨u,j,z,h',k,run,rep,cur,end_,cost⟩ :=
      push_runs a live (pre:=pre) (vs:=vs++post) (by simpa using eq) ptr lt
    obtain ⟨t,ys,q,g,w,loop,out,e,bill⟩ :=
      ih rep (pre:=pre++[v]) (by simpa using eq) cur (end_.trans stop) (by simpa using ord)
    have := a.size_le
    have := rep.size_le
    refine ⟨_,_,_,_,_,(whileNeq_step ne run loop).mono le_rfl ?_,out,?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil] at *; omega
    · simpa [entries,columns] using e
    rw [List.length_cons,Nat.mul_succ];omega

end DCH.Unified.Merger.ColumnRay
