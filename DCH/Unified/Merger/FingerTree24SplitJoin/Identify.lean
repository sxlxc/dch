module

public import DCH.Unified.Merger.FingerTree24SplitJoin.EdgeSplit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def flankField (side : Bool) (row : Record) : Word :=
  if side then (if row item2Field = .nil then row item1Field else row item2Field)
  else row item0Field

def AtEdge (side : Bool) (heap : Rows) (x : ℕ) : Prop :=
  ∃ cell host row, heap.lookup x = some cell ∧ cell parentField = .ptr host ∧
    heap.lookup host = some row ∧ row child0Field ≠ .nil ∧ row item1Field ≠ .nil ∧
    (if side then row nextField = .nil else row prevField = .ptr host) ∧
    flankField side row = .ptr x

theorem peel_slot {α : Type} (side : Bool) (xs : List α) (lo : 0 < xs.length) :
    ∃ x ys, (xs = if side then ys ++ [x] else x :: ys) ∧ ys.length + 1 = xs.length := by
  have ne := List.length_pos_iff.mp lo
  cases side
  · obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil ne
    exact ⟨x,ys,rfl,rfl⟩
  · exact ⟨_,_,(List.dropLast_append_getLast ne).symm,by simp; omega⟩

theorem flank_addr {h : ℕ} {v : NTree (h+1)} {row : Record} {side : Bool} {x : Item}
    {xs : List Item} (its : v.items = if side then xs ++ [x] else x :: xs)
    (le : xs.length = 1 ∨ xs.length = 2)
    (i0 : row item0Field = optPtr (v.items[0]?.map Item.addr))
    (i1 : row item1Field = optPtr (v.items[1]?.map Item.addr))
    (i2 : row item2Field = optPtr (v.items[2]?.map Item.addr)) :
    flankField side row = .ptr x.addr := by
  cases side
  · simp [flankField,i0,its,optPtr]
  rcases le with one|two
  · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp one
    simp [flankField,i1,i2,its,optPtr]
  · obtain ⟨u,w,rfl⟩ := List.length_eq_two.mp two
    simp [flankField,i2,its,optPtr]

theorem identifyEdge {H : ℕ} {t : NTree H} {a f : Rows} {m : Item} {pre suf : List Item}
    {side : Bool} (ord : t.inOrder = pre ++ m :: suf) (nd : t.allAddrs.Nodup)
    (ns : t.NodesStored a t.rootAddr) (dl : ∀ d ≤ H, DLLAt a (t.levelAt d))
    (edge : AtEdge side (a ∪ f) m.addr) :
    ∃ (h : ℕ) (e : EdgeGap side h H), e.tree = t ∧ e.sep = m ∧
      h + 1 ≤ Nat.log 2 (min pre.length suf.length + 1) := by
  obtain ⟨k,u,⟨ri,li,pi,_⟩,bound⟩ := locate_host ord nd ns
  obtain ⟨cell,host,row,hc,ph,hr,internal,wide,pos,slot⟩ := edge
  obtain rfl := Option.some.inj (hc.symm.trans (lookup_union_owned li))
  obtain rfl := Word.ptr.inj (ph.symm.trans pi)
  obtain ⟨r,lr,_,left,right⟩ := u.row ns dl nd
  obtain rfl := Option.some.inj (hr.symm.trans (lookup_union_owned lr))
  have sub : u.sub.NodesStored a (u.ctx.parentOf u.sub.rootAddr) := by
    have all : (u.ctx.plug u.sub).NodesStored a (u.ctx.rootOf u.sub.rootAddr) := by
      rwa [← u.ctx.plug_rootAddr,u.plug]
    exact ((NPath.NodesStored_plug ..).mp all).2
  cases k with
  | zero =>
    obtain ⟨⟨v,hv,_,c0,_⟩,_⟩ := sub
    obtain rfl := Option.some.inj (lr.symm.trans hv)
    exact (internal c0).elim
  | succ h =>
    obtain ⟨⟨v,hv,_,_,_,_,_,i0,i1,i2⟩,_⟩ := sub
    obtain rfl := Option.some.inj (lr.symm.trans hv)
    have lo : 1 < u.sub.items.length := by
      by_contra! small
      rw [i1,List.getElem?_eq_none small] at wide
      exact wide rfl
    have hi := u.sub.hhi
    have len := u.sub.hlen
    obtain ⟨x,xs,its,n⟩ := peel_slot side u.sub.items (by omega)
    obtain ⟨c,cs,kids,nc⟩ := peel_slot side u.sub.children (by omega)
    have eq := flank_addr (v := u.sub) its (by omega) i0 i1 i2
    have hx : x ∈ t.inOrder := by
      rw [← u.plug,u.ctx.plug_inOrder]
      have mem : x ∈ u.sub.inOrder := mem_interleave_its _ _ (by simp [u.sub.hlen])
        (by rw [its]; split <;> simp)
      simp [mem]
    have xeq : x = m := List.inj_on_of_nodup_map (f := Item.addr) (l := t.inOrder)
      (List.nodup_append.mp nd).1 hx (by rw [ord]; simp) (Word.ptr.inj (eq.symm.trans slot))
    subst x
    let rest : NTree (h+1) := ⟨u.sub.addr,xs,cs,by omega,by omega,by omega⟩
    have atSide : (if side then u.ctx.rightLevel (h+1) else u.ctx.leftLevel (h+1)) = [] := by
      split <;> split at pos
      · exact right.mp pos
      · contradiction
      · contradiction
      · exact left.mp pos
    exact ⟨h,⟨u.ctx,u.sub,rest,c,m,rfl,its,kids,atSide⟩,u.plug,rfl,bound⟩
