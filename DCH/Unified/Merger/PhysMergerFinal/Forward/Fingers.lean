module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Seek
public import DCH.Unified.Merger.ColumnRay.RealPosition
import Mathlib.Tactic

/-! A rank tree stores physical addresses. Its keys need only be increasing.
The comparison program reads coordinates through the payload, so that the
same fingers realize a predecessor search in every perturbation. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

variable {s : StoreCol} {o f : Rows} {phi root : ℕ} {l r : List Loc} {wall : Bool}
  {q : Query} {xs ys : List Item}

def Labels (xs : List Item) (vs : List Loc) : Prop :=
  xs.map Item.payload = vs.map (fun v => Word.ptr v.addr)

def leaf (xs : List Item) (i : ℕ) : Word := optPtr (xs[i]?.map Item.addr)

theorem leaf_at {i : ℕ} (hi : i < xs.length) : leaf xs i = .ptr xs[i].addr := by
  rw [leaf,List.getElem?_eq_getElem hi]
  rfl

private theorem itemSeparator {l r : List Item} (sorted : ((l++r).map Item.key).Pairwise (· < ·)) :
    ∃ x, (∀ v ∈ l, Item.key v < x) ∧ (∀ v ∈ r, x < Item.key v) := by
  rw [List.map_append] at sorted
  obtain ⟨a,b,c⟩ := List.pairwise_append.mp sorted
  have left : ∀ v ∈ l, ∀ w ∈ r, Item.key v < Item.key w :=
    fun _ i _ j => c _ (List.mem_map_of_mem i) _ (List.mem_map_of_mem j)
  cases l using List.reverseRecOn with
  | nil =>
    cases r with
    | nil => exact ⟨0,by simp⟩
    | cons w r =>
      refine ⟨Item.key w - 1,by simp,?_⟩
      intro v m
      have h := (List.pairwise_cons.mp (List.pairwise_map.mp b)).1
      rcases List.mem_cons.mp m with rfl|m
      · linarith
      exact (sub_lt_self _ one_pos).trans (h _ m)
  | append_singleton l v =>
    have mx : ∀ u ∈ l++[v], Item.key u ≤ Item.key v := by
      intro u m
      rcases List.mem_append.mp m with m|m
      · exact ((List.pairwise_append.mp (List.pairwise_map.mp a)).2.2 u m v (by simp)).le
      rw [List.mem_singleton.mp m]
    cases r with
    | nil => exact ⟨Item.key v+1,fun u m => (mx u m).trans_lt (lt_add_one _),by simp⟩
    | cons w r =>
      obtain ⟨y,lo,hi⟩ := exists_between (left v (by simp) w (by simp))
      refine ⟨y,fun u m => (mx u m).trans_lt lo,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact hi
      exact hi.trans ((List.pairwise_cons.mp (List.pairwise_map.mp b)).1 z m)


private theorem Labels.mem (h : Labels xs l) {it : Item} (m : it ∈ xs) :
    ∃ v ∈ l, it.payload = .ptr v.addr := by
  have pay : it.payload ∈ xs.map Item.payload := List.mem_map_of_mem m
  rw [show xs.map _ = _ from h] at pay
  obtain ⟨v,mv,e⟩ := List.mem_map.mp pay
  exact ⟨v,mv,e.symm⟩

theorem Labels.length (h : Labels xs l) : xs.length = l.length :=
  by simpa using congrArg List.length (show xs.map _ = _ from h)

theorem held_runs {lo hi n : ℕ} (tree : Tree24Model root (xs++ys) phi o)
    (lx : Labels xs l) (ry : Labels ys r) (heap : s.heap = o ∪ f) (sep : o.Disjoint f)
    (args : q.loaded s) (ready : q.ready f) (loc : ∀ v∈l++r, TaggedLocator f v)
    (part : Partition (test wall q) l r)
    (hl : lo < (xs++ys).length) (hr : hi < (xs++ys).length)
    (left : bankRegs s 24 = leaf (xs++ys) lo)
    (right : bankRegs s 25 = leaf (xs++ys) hi)
    (near : Nat.dist lo xs.length + 1 ≤ n ∨ Nat.dist hi xs.length +1 ≤ n) :
    ∃ t, (seekCode wall).Runs s t (seekFee wall*(1+Nat.log 2 n)) s.size ∧ Fixed s t ∧
      t.reg (cell rItem) = endWord true xs := by
  obtain ⟨H,t,_,ord,nd,sorted,keys,ns,dl,levels,_⟩ := tree
  obtain ⟨x,a,b⟩ := itemSeparator sorted
  have ctx : SearchCtx t o x := ⟨nd,ord.symm ▸ sorted,ns,dl,levels⟩
  have orc : Oracle wall o f x q := by
    refine ⟨sep,ready,?_⟩
    intro i row k lk val
    have mem := isItem ctx keys lk val
    rw [ord,entries,List.map_append] at mem
    rcases List.mem_append.mp mem with m|m
    · obtain ⟨it,mit,e⟩ := List.mem_map.mp m
      obtain ⟨v,h,pay⟩ := lx.mem mit
      obtain ⟨rfl,val'⟩ := Prod.mk.inj e
      exact ⟨v,val'.symm.trans pay,loc v (List.mem_append_left _ h),
        iff_of_true (part.1 v h) (a _ mit),(a _ mit).ne⟩
    obtain ⟨it,mit,e⟩ := List.mem_map.mp m
    obtain ⟨v,h,pay⟩ := ry.mem mit
    obtain ⟨rfl,val'⟩ := Prod.mk.inj e
    exact ⟨v,val'.symm.trans pay,loc v (List.mem_append_right _ h),
      by simp [part.2 v h,(b _ mit).not_gt],(b _ mit).ne'⟩
  have h₁ : lo < t.inOrder.length := by rw [ord];exact hl
  have h₂ : hi < t.inOrder.length := by rw [ord];exact hr
  rw [←ord,leaf_at h₁] at left
  rw [←ord,leaf_at h₂] at right
  have le : ∀ j ∈ xs, Item.key j ≤ x := fun j mj => (a j mj).le
  obtain ⟨u,go,k,ans⟩ := twoFingers_runs (n:=n) ⟨orc,args,heap⟩ ctx h₁ h₂ left right
    (by rw [ord,predIdx,filter_le_eq_take_of_split le b];exact near)
  rw [ord,predWord,filter_le_eq_take_of_split le b] at ans
  exact ⟨_,go,k,by simpa [endWord] using ans⟩

end DCH.Unified.Merger.ColumnRay.Exact
