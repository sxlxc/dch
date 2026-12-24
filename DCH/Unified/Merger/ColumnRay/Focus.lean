module
public import DCH.Unified.Merger.ColumnRay.Lifetime
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

open PerturbCmp

structure Window where
  before : List Loc
  l : Loc
  r : Loc
  after_ : List Loc

def Window.left (v : Window) := v.before ++ [v.l]
def Window.right (v : Window) := v.r :: v.after_
def Window.all (v : Window) := v.left ++ v.right
def Window.small (v : Window) := min v.left.length v.right.length
def Window.tie (v : Window) (w : Loc) := key v.r = key w
def Window.candidate (v : Window) (w : Loc) := if v.tie w then v.r else v.l

structure Brackets (τ : Params) (v : Window) (w : Loc) : Prop where
  left : (v.l.eval τ).1 ≤ (w.eval τ).1
  right : (w.eval τ).1 < (v.r.eval τ).1
  rawL : key v.l ≤ key w
  rawR : key w ≤ key v.r
  sign : Perturb.HasSign (decidePred polyCmpX ![(v.candidate w).point,w.point])
    (((v.candidate w).eval τ).1 - (w.eval τ).1)

structure Block where
  pre : List Item
  a : Item
  b : Item
  suf : List Item

def Block.left (d : Block) := d.pre ++ [d.a]
def Block.right (d : Block) := d.b :: d.suf
def Block.all (d : Block) := d.left ++ d.right
def Block.raw (d : Block) (v : Window) (w : Loc) := if v.tie w then d.b else d.a

structure Layout (d : Block) (v : Window) : Prop where
  pre : entries d.pre = columns v.before
  leftKey : d.a.key = key v.l
  leftPay : d.a.payload = .ptr v.l.addr
  rightKey : d.b.key = key v.r
  rightPay : d.b.payload = .ptr v.r.addr
  suf : entries d.suf = columns v.after_

variable {v : Window} {d : Block} {w : Loc} {τ : Params}

theorem Layout.parts (e : Layout d v) :
    entries d.left = columns v.left ∧ entries d.right = columns v.right ∧
    d.left.length = v.left.length ∧ d.right.length = v.right.length := by
  have a := e.pre
  have b := e.suf
  unfold entries columns at a b
  refine ⟨?_,?_,?_,?_⟩
  · simp [Block.left,Window.left,entries,columns,a,e.leftKey,e.leftPay]
  · simp [Block.right,Window.right,entries,columns,b,e.rightKey,e.rightPay]
  · simpa [Block.left,Window.left] using congrArg List.length a
  simpa [Block.right,Window.right] using congrArg List.length b

theorem unpack {root l r : Word} {p : ℕ} {a : Rows} (h : ColumnTree root l r v.all p a) :
    ∃ d n, Layout d v ∧ root = .ptr n ∧ Tree24Model n d.all p a ∧
      l = endWord false d.left ∧ r = endWord true d.right := by
  obtain ⟨xs,m,e,hl,hr⟩ := Rep.unpack h
  simp only [entries,columns,Window.all,Window.left,Window.right,List.map_append,
    List.map_cons,List.append_assoc,List.singleton_append] at e
  obtain ⟨pre,t,rfl,hp,hq⟩ := List.map_eq_append_iff.mp e
  obtain ⟨i,t,rfl,hi,hq⟩ := List.map_eq_cons_iff.mp hq
  obtain ⟨j,suf,rfl,hj,hs⟩ := List.map_eq_cons_iff.mp hq
  rcases m with ⟨_,bad,_⟩|⟨n,root',hm⟩
  · simp at bad
  have ei := Prod.mk.inj hi
  have ej := Prod.mk.inj hj
  refine ⟨⟨pre,i,j,suf⟩,n,⟨hp,ei.1,ei.2,ej.1,ej.2,hs⟩,root',by simpa [Block.all,
    Block.left,Block.right] using hm,?_,?_⟩
  · rw [hl]; cases pre <;> rfl
  rw [hr,endWord,List.map_append,List.getLast?_append_of_ne_nil _ (by simp)]
  simp [endWord,Block.right]

theorem raw_result (e : Layout d v) (h : Brackets τ v w)
    (ord : (d.all.map Item.key).Pairwise (· < ·)) :
    predWord d.all (key w) = .ptr (d.raw v w).addr ∧
    d.left.length ≤ predIdx d.all (key w) ∧ predIdx d.all (key w) ≤ d.left.length+1 := by
  have left : ∀ i ∈ d.left, i.key ≤ key w := by
    intro i hi
    rcases List.mem_append.mp hi with m|m
    · exact (pairwise_lt_append_left ord i m).le.trans (e.leftKey ▸ h.rawL)
    rw [List.mem_singleton.mp m,e.leftKey];exact h.rawL
  have right : ∀ i ∈ d.suf, d.b.key < i.key := by
    have o := (List.pairwise_append.mp (List.map_append .. ▸ ord)).2.1
    exact fun i m => (List.pairwise_cons.mp o).1 _ (List.mem_map_of_mem m)
  unfold predWord predIdx Block.raw Block.all
  by_cases eq : v.tie w
  · have same : d.b.key = key w := e.rightKey.trans eq
    have le : ∀ i ∈ d.left ++ [d.b], i.key ≤ key w := by
      intro i m
      rcases List.mem_append.mp m with m|m
      · exact left i m
      rw [List.mem_singleton.mp m,same]
    rw [show d.left ++ d.right = d.left ++ [d.b] ++ d.suf by simp [Block.right],
      filter_le_eq_take_of_split le (by rw [←same];exact right)]
    simp [eq,optPtr]
  have gt : key w < d.b.key := e.rightKey.symm ▸ lt_of_le_of_ne h.rawR (Ne.symm eq)
  have aft : ∀ i ∈ d.right, key w < i.key := by
    intro i m
    rcases List.mem_cons.mp m with rfl|m
    · exact gt
    exact gt.trans (right i m)
  rw [filter_le_eq_take_of_split left aft]
  simp [eq,Block.left,optPtr]

end DCH.Unified.Merger.ColumnRay
