module

public import DCH.Unified.Merger.FingerTree24SplitJoin.InnerLoop
public import DCH.Unified.Merger.FingerTree24SplitJoin.FeedLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


namespace Wing
def body : Wing → List Item
  | .empty => []
  | .full t _ => t.inOrder
def pending : Wing → List Item
  | .empty => []
  | .full _ n => [n]
def addresses : Wing → List ℕ
  | .empty => []
  | .full t _ => t.allAddrs

theorem leftOrder (w : Wing) : w.items false = w.body ++ w.pending := by cases w <;> rfl
theorem rightOrder (w : Wing) : w.items true = w.pending ++ w.body := by cases w <;> rfl

theorem pendingStored {w : Wing} {a : Rows} {side : Bool}
    (hs : (w.band 0 side).stored a) : ∀ x ∈ w.pending, ∃ host, ItemStored a host x := by
  cases w with
  | empty => intro x hx; simp [pending] at hx
  | full t n =>
    intro x hx
    obtain rfl : x = n := List.mem_singleton.mp hx
    cases side; exact hs.2; exact hs.1

end Wing

def loose (l : Wing) (v : NTree 0) (r : Wing) := l.pending ++ v.inOrder ++ r.pending

variable {l r : Wing} {v : NTree 0} {a : Rows} {m : Item} {pre suf : List Item}

theorem loose_order : contents l v r = l.body ++ loose l v r ++ r.body := by
  simp [contents,loose,Wing.leftOrder,Wing.rightOrder]

theorem loose_ne : loose l v r ≠ [] := by simp [loose,v.inOrder_nonempty]

theorem loose_len : (loose l v r).length ≤ 5 := by
  have le : v.inOrder.length ≤ 3 := v.hhi
  cases l <;> cases r <;> simp [loose,Wing.pending] <;> omega

theorem Bottom.looseStored (bot : Bottom l v r m a) :
    ∀ x ∈ loose l v r, ∃ host, ItemStored a host x := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · rcases List.mem_append.mp hx with hx|hx
    · exact Wing.pendingStored bot.owned.stored.1.1 x hx
    · exact ⟨_,bot.owned.stored.1.2.1.2 x hx⟩
  · exact Wing.pendingStored bot.owned.stored.2 x hx

theorem Bottom.pieces (bot : Bottom l v r m a) (eq : contents l v r = pre ++ m :: suf) :
    ∃ xs ys, loose l v r = xs ++ m :: ys ∧ pre = l.body ++ xs ∧ suf = ys ++ r.body := by
  have p := bot.pivot
  rw [loose_order] at p
  have sort := bot.owned.sorted
  rw [forest_items,contents,List.map_append,List.pairwise_append] at sort
  have mem : m ∈ loose l v r := by
    rcases List.mem_append.mp p with h|h
    · rcases List.mem_append.mp h with h|h
      · exact (lt_irrefl _ (show m.key < m.key from bot.low m (by rw [Wing.leftOrder]; simp [h]))).elim
      · exact h
    · have high := bot.high
      cases r with
      | empty => simp [Wing.body] at h
      | full t x =>
        have lt := List.pairwise_cons.mp (show List.Pairwise (· < ·) (x.key :: t.inOrder.map Item.key)
          from sort.2.1)
        exact (not_lt_of_ge (show m.key ≤ x.key from high x (List.mem_cons_self ..))
          (lt.1 _ (List.mem_map_of_mem h))).elim
  obtain ⟨xs,ys,ord⟩ := List.append_of_mem mem
  have n := (Band.regular bot.owned.nd).items
  rw [forest_items,eq] at n
  have nd : (pre ++ [m] ++ suf).Nodup := by simpa using List.Nodup.of_map Item.addr n
  rw [loose_order,ord] at eq
  exact ⟨xs,ys,ord,nodup_append_mid_inj nd (by simpa using eq.symm)⟩

theorem bottomPerm {xs ys : List Item} (ord : loose l v r = xs ++ m :: ys) :
    (forest 0 l v r).keys.Perm ([v.addr] ++ ((xs.map Item.addr ++ l.addresses) ++
      (ys.reverse.map Item.addr ++ (r.addresses ++ [m.addr])))) := by
  have perm : (forest 0 l v r).keys.Perm
      ([v.addr] ++ ((loose l v r).map Item.addr ++ (l.addresses ++ r.addresses))) := by
    have e : v.allAddrs = v.inOrder.map Item.addr ++ [v.addr] := by
      simp [NTree.allAddrs,NTree.allItemAddrs,NTree.allNodeAddrs,NTree.nodeLevels,NTree.levelAt]
    cases l <;> cases r <;> rw [List.perm_iff_count] <;> intro i <;>
      simp [forest,Wing.band,Band.single,Band.tree,Band.empty,Wing.pending,Wing.addresses,loose,e,
        List.count_append,List.count_cons] <;> omega
  rw [ord] at perm
  refine perm.trans ?_
  rw [List.perm_iff_count]; intro i
  simp [List.count_append,List.count_cons]; omega
