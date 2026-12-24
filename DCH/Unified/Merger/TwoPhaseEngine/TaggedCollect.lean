module
public import DCH.Unified.Merger.TwoPhaseEngine.Source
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

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

namespace TaggedBuild
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open TaggedLane
open ColumnRay (key columns)

def fetch : Splitter.Micro := .seqList [.read 31 0 2,.read 31 7 3,.read 31 4 31]
def push : Splitter.Code := .seq 27 (fetch.toRoutine 27) Splitter.extendRightRoutine
def collectNodes : Splitter.Code := repeatWhileNeq 31 30 27 push

variable {s : Splitter.Mem} {xs : List Item} {n : ℕ} {h f : Heap}
  {pre vs post lane : List Loc} {j : PointerBridgeSearch.Links}

private theorem advance {v : Loc} (a : Splitter.OpenTreeRep s xs n h f)
    (path : Tagged f lane j) (eq : lane = pre ++ v::vs)
    (ptr : s.reg 31 = .ptr v.node) (ord : ∀ x ∈ xs, x.key < key v) :
    ∃ t k q g w, push.Runs s t w (f.keys.card + 2*(xs.length+1)+1) ∧
      Splitter.OpenTreeRep t (xs ++ [⟨k,key v,.ptr v.addr⟩]) q g f ∧
      t.reg 31 = after vs ∧ t.reg 30 = s.reg 30 ∧
      w + C_pot_ins*q ≤ C_pot_ins*n + Splitter.extendCost + 6 := by
  obtain ⟨l,r,_,_,rd⟩ := read path eq
  have lk := ColumnRay.included a.heap a.disj _ _ rd
  let u := ((s.put 2 (.scalar (key v))).put 3 (.ptr v.addr)).put 31 (after vs)
  have prep : (fetch.toRoutine 27).Runs s u 5 s.size :=
    (Step.sound _ _ (by simp +decide [fetch,Step.seqList,Step.exec,Store.put,ptr,lk,key,u]
                        rfl)).1
  have ready : Splitter.OpenTreeRep u xs n h f :=
    ⟨a.shape,a.heap,a.disj,a.left,a.right,a.count,a.null,a.unit⟩
  obtain ⟨t,k,q,g,w,run,out,keep,cost⟩ := Splitter.extendRightRoutine_runs ready rfl rfl ord
  have := a.size_le
  exact ⟨t,k,q,g,_,(Routine.seq_runs 27 prep run).mono le_rfl (by omega),
    out,keep.1,keep.2,by omega⟩

theorem collectNodes_runs (a : Splitter.OpenTreeRep s xs n h f)
    (path : Tagged f lane j) (eq : lane = pre ++ vs ++ post)
    (ptr : s.reg 31 = after (vs ++ post)) (stop : s.reg 30 = after post)
    (ord : (xs.map Item.key ++ vs.map key).Pairwise (· < ·)) :
    ∃ t ys q g w, collectNodes.Runs s t w (f.keys.card+2*(xs.length+vs.length)+1) ∧
      Splitter.OpenTreeRep t ys q g f ∧ entries ys = entries xs ++ columns vs ∧
      w+C_pot_ins*q ≤ C_pot_ins*n+(Splitter.extendCost+8)*vs.length+1 := by
  induction vs generalizing pre s xs n h with
  | nil =>
    have := a.size_le
    exact ⟨_,_,_,_,_,(whileNeq_done (body:=push) (g:=27) (ptr.trans stop.symm)).mono
      le_rfl (by simp;omega),a,by simp [columns],by simp;omega⟩
  | cons v vs ih =>
    have lt : ∀ i ∈ xs, i.key < key v :=
      fun i m => (List.pairwise_append.mp ord).2.2 _ (List.mem_map_of_mem m) _ (by simp)
    have ne : s.reg 31 ≠ s.reg 30 := by
      rw [ptr,stop]
      have nd := path.nd
      rw [eq,List.map_append,List.map_append] at nd
      cases post with
      | nil => simp [after,DCH.Unified.JoinDelete.optPtr]
      | cons y ys =>
        have sep := (List.nodup_append.mp nd).2.2
        exact fun e => sep v.node (by simp) y.node (by simp) (Word.ptr.inj e)
    obtain ⟨u,k,q,g,w,one,rep,cur,end_,pay⟩ :=
      advance a path (pre:=pre) (vs:=vs++post) (v:=v) (by simpa using eq) ptr lt
    obtain ⟨t,ys,p,o,i,go,out,e,bill⟩ :=
      ih rep (pre:=pre++[v]) (by simpa using eq) cur (end_.trans stop) (by simpa using ord)
    have := a.size_le
    have := rep.size_le
    refine ⟨_,_,_,_,_,(whileNeq_step ne one go).mono le_rfl ?_,out,?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil] at *;omega
    · simpa [entries,columns] using e
    rw [List.length_cons,Nat.mul_succ];omega

end TaggedBuild
end DCH.Unified.Merger.TwoPhaseEngine
