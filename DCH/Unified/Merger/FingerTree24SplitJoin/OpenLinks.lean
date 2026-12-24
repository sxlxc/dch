module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Splice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

/-- At levels through the splice, other subtrees can still be attached
on either side. Record the original order and protect their two links. -/
structure Border where
  original : Rows
  height : ℕ
  level : ℕ → List ℕ

def SameLinks (a b : Rows) (i : ℕ) : Prop :=
  ∀ r, a.lookup i = some r →
    ∃ u, b.lookup i = some u ∧ u prevField = r prevField ∧ u nextField = r nextField

def Border.links (b : Border) (i : Option ℕ) (a : Rows) (xs : List ℕ) : Prop :=
  match i with
  | none => ∀ x ∈ xs, SameLinks b.original a x
  | some d => if d ≤ b.height then xs = b.level d ∧ ∀ x ∈ xs, SameLinks b.original a x
    else DLLAt a xs

namespace Border
variable {b : Border} {i : Option ℕ} {a c : Rows} {xs : List ℕ} {x : ℕ} {r u : Record}

theorem links.congr (h : b.links i a xs) (keep : ∀ x ∈ xs, SameLinks a c x) : b.links i c xs := by
  have trans : (∀ x ∈ xs, SameLinks b.original a x) → ∀ x ∈ xs, SameLinks b.original c x := by
    intro p x hx row hl
    obtain ⟨v,hv,pv,nv⟩ := p x hx row hl
    obtain ⟨w,hw,pw,nw⟩ := keep x hx v hv
    exact ⟨w,hw,pw.trans pv,nw.trans nv⟩
  cases i with
  | none => exact trans h
  | some d =>
    simp only [links] at h ⊢
    split at h <;> split <;> first | exact ⟨h.1,trans h.2⟩ | exact h.congr keep | contradiction

theorem links.fresh (h : b.links i a xs) (nx : x ∉ xs) : b.links i (a.insert x u) xs :=
  h.congr fun y hy v hv => ⟨v,(Finmap.lookup_insert_of_ne _ (fun e : y = x => nx (e ▸ hy))).trans hv,rfl,rfl⟩

theorem links.write (h : b.links i a xs) (hl : a.lookup x = some r)
    (p : u prevField = r prevField) (n : u nextField = r nextField) : b.links i (a.insert x u) xs := by
  refine h.congr fun y _ v hv => ?_
  by_cases eq : y = x
  · subst y; obtain rfl := Option.some.inj (hv.symm.trans hl)
    exact ⟨u,Finmap.lookup_insert _,p,n⟩
  exact ⟨v,(Finmap.lookup_insert_of_ne _ eq).trans hv,rfl,rfl⟩

theorem links.parent {w : Word} (h : b.links i a xs) (hl : a.lookup x = some r) :
    b.links i (a.insert x (Function.update r parentField w)) xs :=
  h.write hl (Function.update_of_ne (by decide) _ _) (Function.update_of_ne (by decide) _ _)

theorem closed {d : ℕ} (gt : b.height < d) : b.links (some d) a xs ↔ DLLAt a xs := by
  simp [links,not_le.mpr gt]

end Border

structure OpenInv (border : Border) {h H : ℕ} (ctx : NPath h H) (fL fR : NTree h) (mid : Item)
    (items : List Item) (owned : Rows) (s : Store24) (frame : Rows) : Prop where
  hheap : s.heap = owned ∪ frame
  hdisj : owned.Disjoint frame
  hregRoot : s.reg rRoot = .ptr (ctx.rootOf fL.rootAddr)
  hregNull : s.reg rNull = .nil
  hregL : s.reg reg5 = .ptr fL.rootAddr
  hregMid : s.reg reg6 = .ptr mid.addr
  hregR : s.reg reg7 = .ptr fR.rootAddr
  hitems : ctx.splitItems fL fR mid = items
  hnodup : (ctx.splitAllAddrs fL fR mid).Nodup
  hsorted : List.Pairwise (· < ·) (items.map Item.key)
  hkeys : owned.keys = (ctx.splitAllAddrs fL fR mid).toFinset
  hctxNodes : ctx.NodesStored owned fL.rootAddr
  hfLNodes : fL.NodesStored owned (ctx.parentOf fL.rootAddr)
  hfRNodes : fR.NodesStored owned fR.rootAddr
  hmidNode : ∃ hMid, ItemStored owned hMid mid
  limit : border.height ≤ h
  hdllI : border.links none owned (items.map Item.addr)
  hdllN : ∀ d ≤ H, border.links (some d) owned (ctx.splitLevel d fL fR)

def OpenTree (border : Border) (H root : ℕ) (items : List Item) (phi : ℕ) (a : Rows) : Prop :=
  ∃ (N : ℕ) (t : NTree N), t.rootAddr = root ∧ t.inOrder = items ∧ t.allAddrs.Nodup ∧
    List.Pairwise (· < ·) (items.map Item.key) ∧ a.keys = t.allAddrs.toFinset ∧
    t.NodesStored a t.rootAddr ∧ border.links none a (t.inOrder.map Item.addr) ∧
    (∀ d ≤ N, border.links (some d) a (t.levelAt d)) ∧ phi = t.credit ∧ H ≤ N ∧ N ≤ H+1
