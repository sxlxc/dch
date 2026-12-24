module
public import DCH.Unified.Merger.ColumnRay.Oracle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

variable {s : StoreCol} {o f : Rows} {phi : ℕ} {l r : List Loc} {wall : Bool}
  {q : Query} {xs ys : List Item}

open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
structure Core (s : StoreCol) (xs ys : List Item) (phi : ℕ) (o f : Rows) : Prop where
  model : Model (bankRegs s 0) (xs++ys) phi o
  first : bankRegs s 24 = endWord false (xs++ys)
  last : bankRegs s 25 = endWord true (xs++ys)
  nil : bankRegs s 26 = .nil
  heap : s.heap = o ∪ f
  sep : o.Disjoint f

def rawSeek (w : Bool) : Program := ifEq (high 0) (high 26)
  ((Step.clear (cell rItem)).toRoutine (port 27)) (seekCode w)
def seekCost (w : Bool) (a b : ℕ) := seekFee w * (1+Nat.log 2 (min a b+2))+2

theorem rawSeek_runs (c : Core s xs ys phi o f) (ex : entries xs = columns l)
    (ey : entries ys = columns r) (args : q.loaded s) (ready : q.ready f)
    (loc : ∀ v ∈ l++r, Locator f v) (p : Partition (test wall q) l r)
    (sort : ((l++r).map key).Pairwise (· < ·)) :
    ∃ t, (rawSeek wall).Runs s t (seekCost wall xs.length ys.length) s.size ∧
      Fixed s t ∧ t.reg (cell rItem) = endWord true xs := by
  rcases c.model with ⟨z,empty,_⟩|⟨n,root,model⟩
  · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty
    have run : ((Step.clear (cell rItem)).toRoutine (port 27)).Runs s
        (s.put (cell rItem) .nil) 1 s.size := (Step.sound _ _ rfl).1
    exact ⟨_,(ifEq_true (x:=high 0) (y:=high 26) (z.trans c.nil.symm) run).mono
      (by unfold seekCost;omega) (by simp),Same.fixed ⟨rfl,keep_put ..⟩,Function.update_self ..⟩
  obtain ⟨x,a,b⟩ := separator sort
  obtain ⟨H,t,_,ord,nd,sorted,keys,ns,dl,levels,_⟩ := id model
  have ctx : SearchCtx t o x := ⟨nd,ord.symm ▸ sorted,ns,dl,levels⟩
  have eall : entries t.inOrder = columns (l++r) := by
    rw [ord,entries,List.map_append,columns,List.map_append];exact congrArg₂ List.append ex ey
  have orc := oracle_of_cut ctx keys eall c.sep ready loc p a b
  have left : ∀ i ∈ xs, i.key ≤ x := by
    intro i m
    have hit : (i.key,i.payload) ∈ entries xs := List.mem_map_of_mem m
    rw [ex] at hit
    obtain ⟨v,h,e⟩ := List.mem_map.mp hit
    rw [←(Prod.mk.inj e).1];exact (a _ h).le
  have right : ∀ i ∈ ys, x < i.key := by
    intro i m
    have hit : (i.key,i.payload) ∈ entries ys := List.mem_map_of_mem m
    rw [ey] at hit
    obtain ⟨v,h,e⟩ := List.mem_map.mp hit
    rw [←(Prod.mk.inj e).1];exact b _ h
  have pos : 0 < t.inOrder.length := by rw [ord];exact List.length_pos_of_ne_nil model.nonempty
  have first := c.first.trans (congrArg (endWord false) ord.symm)
  have last := c.last.trans (congrArg (endWord true) ord.symm)
  rw [endWord,List.head?_map,List.head?_eq_getElem?,List.getElem?_eq_getElem pos] at first
  rw [endWord,List.getLast?_map,List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
  have near : predIdx t.inOrder x + 1 ≤ min xs.length ys.length+2 ∨
      Nat.dist (t.inOrder.length-1) (predIdx t.inOrder x) + 1 ≤ min xs.length ys.length+2 := by
    rw [ord,predIdx,filter_le_eq_take_of_split left right,List.length_append];unfold Nat.dist;omega
  obtain ⟨u,go,k,ans⟩ := seekCode_runs ⟨orc,args,c.heap⟩ ctx pos first last near
  have ne : s.reg (high 0) ≠ s.reg (high 26) := by
    change bankRegs s 0 ≠ bankRegs s 26;rw [root,c.nil];simp
  rw [ord,predWord,filter_le_eq_take_of_split left right] at ans
  exact ⟨_,(ifEq_false ne go).mono (by unfold seekCost;omega) (by simp),k,
    by simpa [endWord] using ans⟩

end DCH.Unified.Merger.ColumnRay.Exact
