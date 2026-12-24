module

public import DCH.Unified.Merger.FingerTree24SplitJoin.CloseLevel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

variable {h : ℕ} {a b f : Rows} {l r : Wing} {m : Item} {v : NTree h}

structure Bottom (l : Wing) (v : NTree 0) (r : Wing) (m : Item) (a : Rows) : Prop where
  owned : (forest 0 l v r).Owned a
  items : DLLAt a ((contents l v r).map Item.addr)
  left : DLLAt a (l.level 0)
  mid : DLLAt a (v.levelAt 0)
  right : DLLAt a (r.level 0)
  low : l.bound false m
  high : r.bound true m
  pivot : m ∈ contents l v r

def Active : {n : ℕ} → Wing → NTree n → Wing → Item → Rows → Prop
  | 0, l, v, r, m, a => Bottom l v r m a
  | d+1, l, v, r, m, a => Scene d l v r m a

theorem Wing.changeHeight {w : Wing} {side : Bool} {i j : ℕ} (le : j ≤ i)
    (close : i ≤ j+1) (st : (w.band i side).stored a)
    (ag : ∀ x, AgreeStruct a b x) (other : ∀ k > i, ∀ x ∈ w.level k, b.lookup x = a.lookup x)
    (done : DLLAt b (w.level i)) : (w.band j side).stored b := by
  have dl : ∀ k > i, DLLAt a (w.level k) := by
    cases w with
    | empty => intro k _ y hy; simp [level] at hy
    | full t n => cases side; exact st.1.2; exact st.2.2
  have dl' (k) (gt : k > j) : DLLAt b (w.level k) := by
    by_cases eq : k = i
    · exact eq.symm ▸ done
    exact dllAt_of_lookup_eq_on (dl k (by omega)) (other k (by omega))
  cases w with
  | empty => trivial
  | full t n =>
    cases side
    · exact ⟨⟨st.1.1.congr fun _ _ => ag _,dl'⟩,st.2.imp fun _ hs => hs.congr (ag _)⟩
    · exact ⟨st.1.imp fun _ hs => hs.congr (ag _),st.2.1.congr fun _ _ => ag _,dl'⟩

theorem Scene.descend (sc : Scene h l v r m a)
    (cl : ClosedLevel a b f (l.level h) v.rootAddr (r.level h)) : Active l v r m b := by
  have reg := Band.regular sc.live.nd
  have eq : (forest h l v r).level h = l.level h ++ [v.rootAddr] ++ r.level h := by
    simp [forest,Band.tree,v.levelAt_self]
  have same (k) (ne : h ≠ k) (x) (hx : x ∈ (forest h l v r).level k) : b.lookup x = a.lookup x :=
    cl.other x (by rw [← eq]; exact fun ht => reg.top _ _ ne ht hx)
  have it := dllAt_of_lookup_eq_on sc.live.items (h2 := b) (fun x hx =>
    cl.other x (by rw [← eq]; exact fun ht => reg.base h hx ht))
  rw [forest_items] at it
  have vdl : ∀ k > h-1, DLLAt b (v.levelAt k) := by
    intro k gt
    by_cases same : k = h
    · rw [same,v.levelAt_self]; exact cl.mid
    rw [v.levelAt_gt (by omega : h < k)]; intro i hi; simp at hi
  have ll := Wing.changeHeight (j := h-1) (Nat.sub_le ..) (by omega) sc.live.stored.1.1
    cl.structural (fun k gt x hx => same k gt.ne x (by simp [forest,hx])) cl.left
  have rr := Wing.changeHeight (j := h-1) (Nat.sub_le ..) (by omega) sc.live.stored.2
    cl.structural (fun k gt x hx => same k gt.ne x (by simp [forest,hx])) cl.right
  have keys : (forest (h-1) l v r).keys = (forest h l v r).keys := by
    cases l <;> cases r <;> rfl
  have own : (forest (h-1) l v r).Owned b := by
    refine ⟨by rw [keys,cl.keys,sc.live.keys],by rw [keys]; exact sc.live.nd,?_,
      ⟨⟨ll,sc.live.stored.1.2.1.congr (fun _ _ => cl.structural _),vdl⟩,rr⟩⟩
    simpa only [forest_items] using sc.live.sorted
  cases h with
  | zero => exact ⟨own,it,cl.left,by rw [v.levelAt_self]; exact cl.mid,cl.right,sc.low,sc.high,sc.pivot⟩
  | succ d =>
    change (forest d l v r).Owned b at own
    refine ⟨⟨own.keys,own.nd,own.sorted,own.stored,by rw [forest_items]; exact it,?_⟩,
      l.down _ sc.left,r.down _ sc.right,sc.low,sc.high,sc.pivot⟩
    intro k hk
    simpa only [forest,Band.level_append,Wing.band_level,Band.tree] using
      dllAt_of_lookup_eq_on (sc.live.levels k (by omega)) (same k (by omega))
