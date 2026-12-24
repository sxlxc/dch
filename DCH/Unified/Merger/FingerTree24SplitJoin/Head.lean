module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Pop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- The old right tree, with one additional item linked in front of its minimum.
Only the node structure still needs to absorb the item. -/
structure Head {H : ℕ} (t : NTree H) (m : Item) (a : Rows) : Prop where
  nd : (m.addr :: t.allAddrs).Nodup
  keys : a.keys = (m.addr :: t.allAddrs).toFinset
  node : t.NodesStored a t.rootAddr
  mid : ∃ host, ItemStored a host m
  dll : DLLAt a (m.addr :: t.allItemAddrs)
  levels : ∀ i, DLLAt a (t.levelAt i)

variable {H : ℕ} {t : NTree H} {m : Item} {c a f : Rows} {s : Store24}

theorem all_levels (t : NTree H) (a : Rows) (dl : ∀ i ≤ H, DLLAt a (t.levelAt i))
    (i : ℕ) : DLLAt a (t.levelAt i) := by
  by_cases hi : i ≤ H
  · exact dl i hi
  rw [t.levelAt_gt (by omega : H < i)]
  intro j hj; simp at hj

theorem separate {a b : Rows} {xs ys : List ℕ} (ha : a.keys = xs.toFinset)
    (hb : b.keys = ys.toFinset) (d : a.Disjoint b) {x} (hx : x ∈ xs) (hy : x ∈ ys) : False :=
  d x (Finmap.mem_keys.mp (ha.symm ▸ List.mem_toFinset.mpr hx))
    (Finmap.mem_keys.mp (hb.symm ▸ List.mem_toFinset.mpr hy))

theorem union_keys {a b : Rows} {xs ys : List ℕ} (ha : a.keys = xs.toFinset)
    (hb : b.keys = ys.toFinset) :
    (a ∪ b).keys = (xs ++ ys).toFinset := by rw [Finmap.keys_union, ha, hb, List.toFinset_append]

theorem union_nd {a b : Rows} {xs ys : List ℕ} (ha : a.keys = xs.toFinset)
    (hb : b.keys = ys.toFinset) (d : a.Disjoint b) (nx : xs.Nodup) (ny : ys.Nodup) :
    (xs ++ ys).Nodup := List.nodup_append.mpr ⟨nx, ny, fun _ hx _ hy eq =>
      separate ha hb d (eq ▸ hx) hy⟩

theorem from_left {a b : Rows} (x : ℕ) : AgreeStruct a (a ∪ b) x :=
  fun row hl => ⟨row, lookup_union_owned hl, fun _ _ => rfl⟩

theorem from_right {a b : Rows} (d : a.Disjoint b) (x : ℕ) : AgreeStruct b (a ∪ b) x := by
  rw [Finmap.union_comm_of_disjoint d]
  exact from_left x

theorem dll_left {a b : Rows} {xs} (h : DLLAt a xs) : DLLAt (a ∪ b) xs :=
  h.congr fun _ _ row hl => ⟨row, lookup_union_owned hl, rfl, rfl⟩

theorem dll_right {a b : Rows} {xs} (d : a.Disjoint b) (h : DLLAt b xs) : DLLAt (a ∪ b) xs := by
  rw [Finmap.union_comm_of_disjoint d]
  exact dll_left h

def headStep : Step R 10 := dllSpliceBeforeStep rPay rItem reg9

theorem headStep_exec {host : ℕ} {g : Reg}
    (nd : t.allAddrs.Nodup) (keys : a.keys = t.allAddrs.toFinset)
    (nodes : t.NodesStored a t.rootAddr) (dll : DLLAt a t.allItemAddrs)
    (levels : ∀ i ≤ H, DLLAt a (t.levelAt i))
    (kc : c.keys = {m.addr}) (ic : ItemStored c host m)
    (dc : c.Disjoint a) (df : (c ∪ a).Disjoint f)
    (gm : g rItem = .ptr m.addr) (gy : g rPay = optPtr t.allItemAddrs.head?) :
    ∃ b g', headStep.exec ⟨g, (c ∪ a) ∪ f⟩ = some ⟨g', b ∪ f⟩ ∧
      Head t m b ∧ b.Disjoint f ∧ b.keys = (c ∪ a).keys ∧
      ∀ i, i ≠ reg9 → g' i = g i := by
  have kc' : c.keys = [m.addr].toFinset := by simpa using kc
  have nn : (m.addr :: t.allAddrs).Nodup := union_nd kc' keys dc (by simp) nd
  have ne := (List.nodup_cons.mp nn).1
  have nei : m.addr ∉ t.allItemAddrs := fun h => ne (List.mem_append_left _ h)
  have ny := (List.nodup_append.mp nd).1
  have neList : t.allItemAddrs ≠ [] := by simpa [NTree.allItemAddrs] using t.inOrder_nonempty
  obtain ⟨y, ys, eq⟩ := List.exists_cons_of_ne_nil neList
  have gY : g rPay = .ptr y := by rw [gy, eq]; rfl
  have ky : m.addr ∈ (c ∪ a).keys := by simp [Finmap.keys_union, kc]
  obtain ⟨b, ex, db, kb, links, st, other⟩ := dllSpliceBeforeStep_exec
    (rT := rPay) (rN := rItem) (rP := reg9) (by decide) (by decide)
    ⟨g, (c ∪ a) ∪ f⟩ (c ∪ a) f [] ys y m.addr rfl df gY gm
    (by simpa [eq] using dll_right dc dll) (by simpa [eq] using ny) ky (by simpa [eq] using nei)
  refine ⟨b, _, ex, ⟨nn, kb.trans (union_keys kc' keys),
    nodes.congr (fun x _ => agreeStruct_trans (from_right dc x) (st x)),
    ⟨host, ic.congr (agreeStruct_trans (from_left _) (st _))⟩, by rw [eq]; exact links,
    ?_⟩, db, kb, fun _ hi => Function.update_of_ne hi _ _⟩
  intro i
  refine dllAt_of_lookup_eq_on (dll_right dc (all_levels t a levels i)) ?_
  intro x hx
  have mx := node_mem hx
  have no := nodup_ne_of_mem_lr nd (a := y) (by rw [eq]; simp) mx
  exact other _ no.symm (fun e => ne (List.mem_append_right _ (e ▸ mx)))
    (by intro p ps h; simp at h)

theorem Head.firstStored (hd : Head t m a) (U : Edge false t 0)
    {x : Item} {ys : List Item} (eq : U.sub.items = x :: ys) :
    ItemStored a U.sub.addr x := (U.stored hd.node).2.2 x (by rw [eq]; simp)
