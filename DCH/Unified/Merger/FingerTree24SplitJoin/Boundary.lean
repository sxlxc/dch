module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Distance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- The exact condition tested at a node, including the left self-loop. -/
theorem boundary_fields {xs ys : List ℕ} {a : Rows} {x : ℕ} {row : Record}
    (dll : DLLAt a (xs ++ [x] ++ ys)) (nd : (xs ++ [x] ++ ys).Nodup)
    (hl : a.lookup x = some row) :
    (row prevField = .ptr x ↔ xs = []) ∧ (row nextField = .nil ↔ ys = []) := by
  have i : xs.length < (xs ++ [x] ++ ys).length := by simp
  obtain ⟨u, look, prev, next⟩ := dll xs.length i
  have atX : (xs ++ [x] ++ ys)[xs.length]'i = x := by simp [List.append_assoc]
  rw [atX] at look
  have eq := Option.some.inj (look.symm.trans hl)
  subst u
  constructor
  · by_cases emp : xs = []
    · subst xs; simp [prev, optPtr]
    have pos := List.length_pos_iff.mpr emp
    have j : xs.length-1 < xs.length := by omega
    have ne := nodup_ne_of_mem_lr (List.nodup_append.mp nd).1
      (List.getElem_mem j) (List.mem_singleton_self x)
    rw [prev,List.getElem?_append_left (by simp : xs.length-1 < (xs ++ [x]).length),
      List.getElem?_append_left j,List.getElem?_eq_getElem j]
    simp [optPtr,ne,emp]
  · rw [next,List.getElem?_append_right (by simp : (xs ++ [x]).length ≤ xs.length+1)]
    cases ys <;> simp [optPtr]

variable {H h : ℕ} {t : NTree H} {m : Item} {a : Rows}

structure Focus (t : NTree H) (m : Item) (h : ℕ) where
  ctx : NPath h H
  sub : NTree h
  plug : ctx.plug sub = t
  contains : m ∈ sub.inOrder

def Focus.onSide (e : Focus t m h) := e.ctx.leftLevel h = [] ∨ e.ctx.rightLevel h = []

theorem Focus.row (e : Focus t m h) (hs : t.NodesStored a t.rootAddr)
    (dl : ∀ i ≤ H, DLLAt a (t.levelAt i)) (nd : t.allAddrs.Nodup) :
    ∃ r, a.lookup e.sub.rootAddr = some r ∧
      r parentField = .ptr (e.ctx.parentOf e.sub.rootAddr) ∧
      (r prevField = .ptr e.sub.rootAddr ↔ e.ctx.leftLevel h = []) ∧
      (r nextField = .nil ↔ e.ctx.rightLevel h = []) := by
  have sub : e.sub.NodesStored a (e.ctx.parentOf e.sub.rootAddr) := by
    have all : (e.ctx.plug e.sub).NodesStored a (e.ctx.rootOf e.sub.rootAddr) := by
      rwa [← e.ctx.plug_rootAddr, e.plug]
    exact ((NPath.NodesStored_plug ..).mp all).2
  obtain ⟨r, hl, hp, _⟩ := e.sub.node_row_stored sub
  have lv := dl h e.ctx.height_le
  have n := level_nd nd h
  rw [← e.plug,e.ctx.plug_levelAt_le _ le_rfl,e.sub.levelAt_self] at lv n
  exact ⟨r,hl,hp,boundary_fields lv n hl⟩

theorem Focus.parent (e : Focus t m h) (more : ¬e.onSide) :
    ∃ u : Focus t m (h+1), u.sub.rootAddr = e.ctx.parentOf e.sub.rootAddr := by
  obtain ⟨ctx,sub,plug,hm⟩ := e
  cases ctx with
  | top => exact (more (.inl rfl)).elim
  | @up h H p li ri lc rc nl nr lo hi out =>
    let node : NTree (h+1) := ⟨p,li ++ ri,lc ++ [sub] ++ rc,
      by simpa using lo,by simpa using hi,by simp; omega⟩
    refine ⟨⟨out,node,plug,?_⟩,rfl⟩
    change m ∈ interleave ((lc ++ [sub] ++ rc).map NTree.inOrder) (li ++ ri)
    rw [List.map_append,List.map_append,List.map_singleton,
      interleave_split _ _ _ _ _ (by simp [nl]) (by simp [nr])]
    exact List.mem_append_left _ (List.mem_append_right _ hm)

theorem locate_host {pre suf : List Item} (ord : t.inOrder = pre ++ m :: suf)
    (nd : t.allAddrs.Nodup) (ns : t.NodesStored a t.rootAddr) :
    ∃ (h : ℕ) (e : Focus t m h), ItemStored a e.sub.rootAddr m ∧
      h ≤ Nat.log 2 (min pre.length suf.length + 1) := by
  have sub {k : ℕ} {ctx : NPath k H} {v : NTree k} (hp : ctx.plug v = t) :
      v.NodesStored a (ctx.parentOf v.rootAddr) := by
    have all : (ctx.plug v).NodesStored a (ctx.rootOf v.rootAddr) := by
      rwa [← ctx.plug_rootAddr, hp]
    exact ((NPath.NodesStored_plug ..).mp all).2
  match t.locateItem m (by rw [ord]; simp) with
  | .bottom ctx leaf li ri plug items =>
    have mem : m ∈ leaf.items := by rw [items]; simp
    exact ⟨0,⟨ctx,leaf,plug,mem⟩,(sub plug).2 m mem,Nat.zero_le _⟩
  | .internal ctx node li ri lc x y rc plug its cs nl nr =>
    have mem : m ∈ node.items := by rw [its]; simp
    have mi : m ∈ node.inOrder :=
      mem_interleave_its _ _ (by simp [node.hlen]) mem
    exact ⟨_,⟨ctx,node,plug,mi⟩,(sub plug).2.1 m mem,host_bound plug its cs nl nr ord nd⟩
