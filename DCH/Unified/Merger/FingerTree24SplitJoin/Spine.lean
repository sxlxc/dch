module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Links
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


variable {A B h : ℕ} {l : NTree A} {r : NTree B} {m : Item} {a b f : Rows}

theorem node_mem {x : ℕ} (hx : x ∈ l.levelAt h) : x ∈ l.allNodeAddrs := by
  refine (l.mem_allNodeAddrs_iff x).mpr ⟨h, ?_, hx⟩
  by_contra! hh
  rw [l.levelAt_gt hh] at hx
  contradiction

theorem root_mem (t : NTree A) : t.rootAddr ∈ t.allAddrs :=
  List.mem_append.mpr (.inr (node_mem (h := A) (by rw [t.levelAt_self]; simp)))

theorem level_ne {i j x y : ℕ} (nd : l.allAddrs.Nodup) (ne : i ≠ j)
    (hx : x ∈ l.levelAt i) (hy : y ∈ l.levelAt j) : x ≠ y := by
  have pw := List.pairwise_iff_getElem.mp
    (List.nodup_flatten.mp (List.nodup_append.mp nd).2.1).2
  have hi : i < l.nodeLevels.length := by
    simp [NTree.nodeLevels]
    by_contra! hi
    rw [l.levelAt_gt (by omega : A < i)] at hx
    contradiction
  have hj : j < l.nodeLevels.length := by
    simp [NTree.nodeLevels]
    by_contra! hj
    rw [l.levelAt_gt (by omega : A < j)] at hy
    contradiction
  have xi : x ∈ l.nodeLevels[i] := by simpa [NTree.nodeLevels] using hx
  have yj : y ∈ l.nodeLevels[j] := by simpa [NTree.nodeLevels] using hy
  rintro rfl
  rcases lt_or_gt_of_ne ne with h | h
  · exact pw i j hi hj h xi yj
  · exact pw j i hj hi h yj xi

theorem level_nd (nd : l.allAddrs.Nodup) (i : ℕ) : (l.levelAt i).Nodup := by
  by_cases hi : i ≤ A
  · exact (List.nodup_flatten.mp (List.nodup_append.mp nd).2.1).1 _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  rw [l.levelAt_gt (by omega : A < i)]
  simp

/-- An extreme subtree, with its zipper and a certificate for every lower level. -/
structure Edge (right : Bool) {H : ℕ} (t : NTree H) (k : ℕ) where
  ctx : NPath k H
  sub : NTree k
  plug : ctx.plug sub = t
  outside : (if right then ctx.rightInOrder else ctx.leftInOrder) = []
  levels : ∀ i ≤ H, (if right then ctx.rightLevel i else ctx.leftLevel i) = []

namespace Edge
variable {side : Bool}

theorem endpoint (e : Edge side l h) :
    (if side then (l.levelAt h).getLast? else (l.levelAt h).head?) = some e.sub.rootAddr := by
  have z := e.levels h e.ctx.height_le
  rw [← congrArg (NTree.levelAt h) e.plug, e.ctx.plug_levelAt_le _ le_rfl, e.sub.levelAt_self]
  cases side <;> simp at z <;> simp [z]

theorem mem (e : Edge side l h) : e.sub.rootAddr ∈ l.levelAt h := by
  rw [← congrArg (NTree.levelAt h) e.plug, e.ctx.plug_levelAt_le _ le_rfl, e.sub.levelAt_self]
  simp

theorem root_iff (e : Edge side l h) (nd : l.allAddrs.Nodup) :
    e.sub.rootAddr = l.rootAddr ↔ h = A := by
  constructor
  · intro eq
    by_contra ne
    exact level_ne nd ne e.mem (by rw [l.levelAt_self]; simp) eq
  · intro eq
    have hm := e.mem
    subst h
    rw [l.levelAt_self] at hm
    exact List.mem_singleton.mp hm

theorem top (e : Edge side l A) : e.sub = l := by
  obtain ⟨ctx, sub, hp, _, _⟩ := e
  exact (show ∀ {i j : ℕ} (p : NPath i j) (t : NTree i), i = j →
      HEq t (p.plug t) from by
    intro i j p t eq
    cases p with
    | top => rfl
    | up _ _ _ _ _ _ _ _ _ o => have := o.height_le; omega) ctx sub rfl
    |>.trans (heq_of_eq hp) |> eq_of_heq

theorem stored (e : Edge side l h) (hs : l.NodesStored a l.rootAddr) :
    e.ctx.NodesStored a e.sub.rootAddr ∧
    e.sub.NodesStored a (e.ctx.parentOf e.sub.rootAddr) := by
  apply (NPath.NodesStored_plug ..).mp
  rwa [← e.ctx.plug_rootAddr, e.plug]

theorem ascend (e : Edge side l h) (lt : h < A) :
    ∃ e' : Edge side l (h + 1), e'.sub.rootAddr = e.ctx.parentOf e.sub.rootAddr := by
  obtain ⟨ctx, sub, hp, hi, hl⟩ := e
  cases ctx with
  | top => omega
  | @up h H addr li ri lc rc nl nr lo hi' out =>
    let p : NTree (h + 1) := ⟨addr, li ++ ri, lc ++ [sub] ++ rc,
      by simpa using lo, by simpa using hi', by simp; omega⟩
    refine ⟨⟨out, p, hp, ?_, ?_⟩, rfl⟩
    · cases side <;> simp [NPath.leftInOrder, NPath.rightInOrder] at hi ⊢
      · exact hi.1
      · exact hi.2
    · intro i le
      specialize hl i le
      cases side <;> simp [NPath.leftLevel, NPath.rightLevel] at hl ⊢
      · exact hl.1
      · exact hl.2

end Edge

def together (l : NTree A) (m : Item) (r : NTree B) :=
  l.allAddrs ++ [m.addr] ++ r.allAddrs

def sequenceOf (l : NTree A) (m : Item) (r : NTree B) :=
  l.inOrder ++ [m] ++ r.inOrder

/-- The lower k levels have been joined, and the upper levels are still separate. -/
structure Joining (l : NTree A) (m : Item) (r : NTree B) (k : ℕ) (a f : Rows) : Prop where
  disj : a.Disjoint f
  keys : a.keys = (together l m r).toFinset
  nd : (together l m r).Nodup
  sorted : List.Pairwise (· < ·) ((sequenceOf l m r).map Item.key)
  left : l.NodesStored a l.rootAddr
  right : r.NodesStored a r.rootAddr
  mid : ∃ p, ItemStored a p m
  items : DLLAt a ((sequenceOf l m r).map Item.addr)
  done : ∀ i < k, DLLAt a (l.levelAt i ++ r.levelAt i)
  todo : ∀ i ≥ k, DLLAt a (l.levelAt i) ∧ DLLAt a (r.levelAt i)

namespace Joining

theorem parts (j : Joining l m r h a f) :
    l.allAddrs.Nodup ∧ r.allAddrs.Nodup ∧ m.addr ∉ l.allAddrs ∧ m.addr ∉ r.allAddrs ∧
    ∀ x ∈ l.allAddrs, ∀ y ∈ r.allAddrs, x ≠ y := by
  have ⟨n, nr, sep⟩ := List.nodup_append.mp j.nd
  have ⟨nl, _, sep'⟩ := List.nodup_append.mp n
  exact ⟨nl, nr, fun hx => sep' _ hx _ (List.mem_singleton_self _) rfl,
    fun hy => sep _ (by simp) _ hy rfl,
    fun x hx y hy => sep x (List.mem_append_left _ hx) y hy⟩

theorem advance (j : Joining l m r h a f) (L : Edge true l h) (U : Edge false r h)
    {g : Reg} (gl : g reg5 = .ptr L.sub.rootAddr) (gr : g reg7 = .ptr U.sub.rootAddr) :
    ∃ b : Rows, (bridge reg5 reg7).exec ⟨g, a ∪ f⟩ = some ⟨g, b ∪ f⟩ ∧
      Joining l m r (h+1) b f := by
  obtain ⟨nl, nr, ml, mr, sep⟩ := j.parts
  have xl := node_mem L.mem
  have yr := node_mem U.mem
  have cross {i d x y : ℕ} (hx : x ∈ l.levelAt i) (hy : y ∈ r.levelAt d) : x ≠ y :=
    sep x (List.mem_append_right _ (node_mem hx)) y (List.mem_append_right _ (node_mem hy))
  have nd : (l.levelAt h ++ r.levelAt h).Nodup :=
    List.nodup_append.mpr ⟨level_nd nl _, level_nd nr _, fun _ hx _ hy => cross hx hy⟩
  obtain ⟨b, ex, db, ch, dl⟩ := bridge_exec j.disj gl gr L.endpoint U.endpoint nd
    (j.todo h le_rfl).1 (j.todo h le_rfl).2
  have keep {i x : ℕ} (ne : i ≠ h) (hx : x ∈ l.levelAt i ∨ x ∈ r.levelAt i) :
      b.lookup x = a.lookup x := by
    rcases hx with hx | hx
    · exact ch.other _ (level_ne nl ne hx L.mem) (cross hx U.mem)
    · exact ch.other _ (cross L.mem hx).symm (level_ne nr ne hx U.mem)
  refine ⟨b, ex, db, ch.keys.trans j.keys, j.nd, j.sorted,
    j.left.congr (fun i _ => ch.structural i), j.right.congr (fun i _ => ch.structural i),
    j.mid.imp (fun _ hs => hs.congr (ch.structural _)), dllAt_of_lookup_eq_on j.items ?_, ?_, ?_⟩
  · intro x hx
    simp only [sequenceOf, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact ch.other x (nodup_ne_of_mem_lr nl hx xl)
        (sep _ (List.mem_append_left _ hx) _ (List.mem_append_right _ yr))
    · exact ch.other _ (fun e => ml (e.symm ▸ List.mem_append_right _ xl))
        (fun e => mr (e.symm ▸ List.mem_append_right _ yr))
    · exact ch.other x (sep _ (List.mem_append_right _ xl) _ (List.mem_append_left _ hx)).symm
        (nodup_ne_of_mem_lr nr hx yr)
  · intro i hi
    by_cases eq : i = h
    · exact eq.symm ▸ dl
    exact dllAt_of_lookup_eq_on (j.done i (by omega)) fun _ hx => keep eq (List.mem_append.mp hx)
  · intro i hi
    exact ⟨dllAt_of_lookup_eq_on (j.todo i (by omega)).1 (fun _ hx => keep (by omega) (.inl hx)),
      dllAt_of_lookup_eq_on (j.todo i (by omega)).2 (fun _ hx => keep (by omega) (.inr hx))⟩
end Joining
