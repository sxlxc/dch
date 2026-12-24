module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Single
public import DCH.Machine.RegisterBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- Direction true selects the right endpoint. -/
def atEnd (back : Bool) (xs : List Item) (m : Item) :=
  if back then xs ++ [m] else m :: xs

def endWord (back : Bool) (xs : List Item) :=
  optPtr (if back then (xs.map Item.addr).getLast? else (xs.map Item.addr).head?)

theorem atEnd_word (back : Bool) (xs : List Item) (m : Item) :
    endWord back (atEnd back xs m) = .ptr m.addr := by
  cases back <;> simp [atEnd, endWord, optPtr]

theorem atEnd_length (back : Bool) (xs : List Item) (m : Item) :
    (atEnd back xs m).length = xs.length + 1 := by cases back <;> simp [atEnd]

def inward (back : Bool) := if back then prevField else nextField

theorem end_row {p q : ℕ} {a : Rows} {xs : List Item} {m : Item} {back : Bool}
    (model : Tree24Model p (atEnd back xs m) q a) (ne : xs ≠ []) :
    ∃ row, a.lookup m.addr = some row ∧ row (inward back) = endWord back xs := by
  obtain ⟨_, _, _, order, _, _, _, _, dl, _⟩ := model
  rw [order] at dl
  cases back with
  | false =>
    change DLLAt a (m.addr :: xs.map Item.addr) at dl
    obtain ⟨row, hl, _, hn⟩ := dl 0 (by simp)
    exact ⟨row, hl, by simpa [inward, endWord, List.head?_eq_getElem?] using hn⟩
  | true =>
    simp only [atEnd, ↓reduceIte, List.map_append, List.map_singleton] at dl
    let ads := xs.map Item.addr
    have pos : 0 < ads.length := by simp [ads, List.length_pos_iff, ne]
    have idx : ads.length < (ads ++ [m.addr]).length := by simp
    obtain ⟨row, hl, hp, _⟩ := dl _ idx
    have get : (ads ++ [m.addr])[ads.length]'idx = m.addr := by simp
    rw [get] at hl
    refine ⟨row, hl, ?_⟩
    change row prevField = optPtr ads.getLast?
    rw [hp, List.getElem?_append_left (by omega : ads.length - 1 < ads.length),
      List.getLast?_eq_getElem?]

def removeEnd (back : Bool) : Prog24 := if back then popRoutine else popFirstRoutine

theorem removeEnd_runs {s : Store24} {a f : Rows} {xs : List Item} {m : Item} {back : Bool}
    {p q : ℕ} (hm : Tree24Model p (atEnd back xs m) q a)
    (hh : s.heap = a ∪ f) (hd : a.Disjoint f)
    (hr : s.reg rRoot = .ptr p) (hi : s.reg rItem = .ptr m.addr) :
    ∃ t b c host phi' k,
      (removeEnd back).Runs s t k s.size ∧ t.size ≤ s.size ∧ Saved s t ∧ t.reg rNull = .nil ∧
      t.heap = b ∪ (c ∪ f) ∧ b.Disjoint (c ∪ f) ∧ c.Disjoint f ∧
      c.keys = {m.addr} ∧ ItemStored c host m ∧ Model (t.reg rRoot) xs phi' b ∧
      k + K_del * phi' ≤ K_del * q + popCost := by
  cases back
  · exact popFirstRoutine_runs hm hh hd hr hi
  · exact popRoutine_runs hm hh hd hr hi

def extractEnd (back : Bool) : Prog24 :=
  Routine.seq rGuard ((Step.read rItem (inward back) reg21).toRoutine rGuard)
    (Routine.seq rGuard (removeEnd back) (singleStep.toRoutine rGuard))

def extractCost := popCost + singleStep.cost + 3

theorem extractEnd_runs {s : Store24} {a f : Rows} {xs : List Item} {m : Item} {back : Bool}
    {p : ℕ} (hm : Model (s.reg rRoot) (atEnd back xs m) p a) (ne : xs ≠ [])
    (hh : s.heap = a ∪ f) (hd : a.Disjoint f) (hi : s.reg rItem = .ptr m.addr) :
    ∃ t b c rt q k, (extractEnd back).Runs s t k (s.size+1) ∧
      t.heap = c ∪ (b ∪ f) ∧ c.Disjoint (b ∪ f) ∧ b.Disjoint f ∧
      t.reg rItem = .ptr m.addr ∧ t.reg rKey = s.reg rKey ∧ t.reg rPay = s.reg rPay ∧
      t.reg reg21 = endWord back xs ∧ t.reg reg4 = .ptr rt ∧
      Model (t.reg rRoot) xs q b ∧ Tree24Model rt [m] 1 c ∧
      k + K_del * q ≤ K_del * p + extractCost := by
  rcases hm with ⟨_, emp, _⟩ | ⟨root, hr, model⟩
  · have := atEnd_length back xs m; rw [emp] at this; simp at this
  obtain ⟨row, hl, val⟩ := end_row model ne
  let u := s.put reg21 (row (inward back))
  have rd := Step.exec_read rItem (inward back) reg21 (s := s) hi
    (show s.heap.lookup m.addr = _ by rw [hh]; exact lookup_union_owned hl)
  have run := ((Step.read rItem (inward back) reg21).sound rGuard rd).1
  have keep (i) (n : i ≠ reg21) : u.reg i = s.reg i := Function.update_of_ne n _ _
  obtain ⟨v, b, c, host, q, k, pop, sz, save, gn, hv, db, dc, kc, ic, mod, cost⟩ :=
    removeEnd_runs (s := u) model hh hd ((keep _ (by decide)).trans hr) ((keep _ (by decide)).trans hi)
  obtain ⟨dbc, dbf⟩ := (Finmap.disjoint_union_right ..).mp db
  have dcb := Finmap.Disjoint.symm _ _ dbc
  rw [← Finmap.union_assoc, Finmap.union_comm_of_disjoint dbc, Finmap.union_assoc] at hv
  have item := save.item.trans ((keep _ (by decide)).trans hi)
  obtain ⟨t, c', rt, ex, ht, dc', reg, kept, tm⟩ :=
    singleStep_exec hv ((Finmap.disjoint_union_right ..).mpr ⟨dcb, dc⟩) kc ic item gn
  have full := Routine.seq_runs rGuard run (Routine.seq_runs rGuard pop (singleStep.sound rGuard ex).1)
  refine ⟨t, b, c', rt, q, _, full.mono le_rfl ?_, ht, dc', dbf, (kept _ (by decide)).trans item,
    (kept _ (by decide)).trans (save.key.trans (keep _ (by decide))),
    (kept _ (by decide)).trans (save.pay.trans (keep _ (by decide))), ?_, reg, ?_, tm, ?_⟩
  · change max (s.size + 0) (max s.size (v.size + 1)) ≤ _
    change v.size ≤ s.size at sz
    omega
  · rw [kept _ (by decide), save.prev]; dsimp only [u, Store.put]; rw [Function.update_self, val]
  · rwa [kept _ (by decide)]
  · change 1 + 1 + (k + 1 + singleStep.cost) + _ ≤ _
    unfold extractCost; omega
