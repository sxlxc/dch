module
public import DCH.Unified.Merger.ColumnRay.SimSeek
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

variable {H : ℕ} {tree : NTree H} {wall : Bool} {o f : Rows} {x : ℝ} {q : Query}
  {s : StoreCol} {h i : ℕ}

theorem isItem (ctx : SearchCtx tree o x) (keys : o.keys = tree.allAddrs.toFinset)
    {i : ℕ} {row : Record} {k : ℝ} (lk : o.lookup i = some row) (v : row lowField = .scalar k) :
    (k,row payloadField) ∈ entries tree.inOrder := by
  have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [keys,List.mem_toFinset,NTree.allAddrs] at m
  rcases List.mem_append.mp m with a|b
  · obtain ⟨it,mem,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,rd,_,_,_,_,_,val,_,pay⟩ := tree.item_stored_of_mem_inOrder ctx.hnodes it mem
    obtain rfl := Option.some.inj (rd.symm.trans lk)
    exact List.mem_map.mpr ⟨it,mem,Prod.ext (Word.scalar.inj (val.symm.trans v)) pay.symm⟩
  obtain ⟨level,hit,mem⟩ := List.mem_flatten.mp b
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hit
  have le := Nat.le_of_lt_succ (List.mem_range.mp hd)
  rw [←tree.nodesAt_map_rootAddr d le] at mem
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,st,_⟩ := tree.nodesAt_stored d _ le ctx.hnodes u hu
  obtain ⟨rr,rd,_,item,_⟩ := u.node_row_stored st
  obtain rfl := Option.some.inj (rd.symm.trans lk)
  change rr item0Field = _ at v
  rw [item] at v
  cases e : u.nodeItems[0]? <;> simp [e,optPtr] at v

def Partition (test : Loc → Bool) (l r : List Loc) :=
  (∀ v ∈ l, test v = true) ∧ (∀ v ∈ r, test v = false)

theorem separator {l r : List Loc} (sorted : ((l++r).map key).Pairwise (· < ·)) :
    ∃ x, (∀ v ∈ l, key v < x) ∧ (∀ v ∈ r, x < key v) := by
  rw [List.map_append] at sorted
  obtain ⟨a,b,c⟩ := List.pairwise_append.mp sorted
  have left : ∀ v ∈ l, ∀ w ∈ r, key v < key w :=
    fun _ i _ j => c _ (List.mem_map_of_mem i) _ (List.mem_map_of_mem j)
  cases l using List.reverseRecOn with
  | nil =>
    cases r with
    | nil => exact ⟨0,by simp⟩
    | cons w r =>
      refine ⟨key w - 1,by simp,?_⟩
      intro v m
      have h := (List.pairwise_cons.mp (List.pairwise_map.mp b)).1
      rcases List.mem_cons.mp m with rfl|m
      · linarith
      exact (sub_lt_self _ one_pos).trans (h _ m)
  | append_singleton l v =>
    have mx : ∀ u ∈ l++[v], key u ≤ key v := by
      intro u m
      rcases List.mem_append.mp m with m|m
      · exact ((List.pairwise_append.mp (List.pairwise_map.mp a)).2.2 u m v (by simp)).le
      rw [List.mem_singleton.mp m]
    cases r with
    | nil => exact ⟨key v+1,fun u m => (mx u m).trans_lt (lt_add_one _),by simp⟩
    | cons w r =>
      obtain ⟨y,lo,hi⟩ := exists_between (left v (by simp) w (by simp))
      refine ⟨y,fun u m => (mx u m).trans_lt lo,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact hi
      exact hi.trans ((List.pairwise_cons.mp (List.pairwise_map.mp b)).1 z m)

theorem oracle_of_cut {l r : List Loc}
    (ctx : SearchCtx tree o x) (keys : o.keys = tree.allAddrs.toFinset)
    (eq : entries tree.inOrder = columns (l++r)) (sep : o.Disjoint f)
    (ready : q.ready f) (loc : ∀ v ∈ l++r, Locator f v) (p : Partition (test wall q) l r)
    (a : ∀ v ∈ l, key v < x) (b : ∀ v ∈ r, x < key v) : Oracle wall o f x q := by
  refine ⟨sep,ready,?_⟩
  intro i row k lk val
  have m := isItem ctx keys lk val
  rw [eq] at m
  obtain ⟨v,hv,e⟩ := List.mem_map.mp m
  obtain ⟨rfl,pay⟩ := Prod.mk.inj e
  refine ⟨v,pay.symm,(loc v hv).tagged,?_⟩
  rcases List.mem_append.mp hv with h|h
  · exact ⟨iff_of_true (p.1 v h) (a v h),(a v h).ne⟩
  exact ⟨by simp [p.2 v h,(b v h).not_gt],(b v h).ne'⟩

end DCH.Unified.Merger.ColumnRay.Exact
