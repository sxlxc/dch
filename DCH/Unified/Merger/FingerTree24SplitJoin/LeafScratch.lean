module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Serve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- The now unused bottom node holds the outside tree's handles during
the two short insertion loops. It is released on return. -/
def stashLeaf : Step S 10 := Step.seqList [
  .write srcRoot 0 24,.write srcRoot 1 25,.write srcRoot 2 26,.write srcRoot 3 27,
  .write srcRoot 4 (lo reg4),.write srcRoot 5 (lo reg9),.write srcRoot 6 (lo reg10),
  .copy srcItem stopReg,.copy (lo reg6) srcItem]

def swapLeaf : Step S 10 := Step.seqList [.write srcRoot 7 accRoot,
  .read srcRoot 4 accRoot,.read srcRoot 5 accItem,.read srcRoot 6 srcItem]

def freeLeaf : Step S 10 := Step.seqList [.read srcRoot 0 24,.read srcRoot 1 25,
  .read srcRoot 2 26,.read srcRoot 3 27,.read srcRoot 7 srcItem,.free srcRoot,.copy srcItem srcRoot]

structure Preserved (s t : Mem) : Prop where
  a : t.reg 24 = s.reg 24
  b : t.reg 25 = s.reg 25
  c : t.reg 26 = s.reg 26
  d : t.reg 27 = s.reg 27

structure Stashed (s : Mem) (row : Record) : Prop where
  a : row 0 = s.reg 24
  b : row 1 = s.reg 25
  c : row 2 = s.reg 26
  d : row 3 = s.reg 27

variable {s : Mem} {row : Record} {p : ℕ} {f : Rows} {g : Fin S → Word}

theorem cellDisj (n : p ∉ f) : (cell p row).Disjoint f :=
  fun _ hi => (cell_mem.mp hi).symm ▸ n

@[simp] theorem cellCard (p : ℕ) (row : Record) : (cell p row).keys.card = 1 := by
  have k : (cell p row).keys = {p} := by ext i; simp [Finmap.mem_keys,cell_mem]
  rw [k,Finset.card_singleton]

theorem writeCell (i : Fin 10) (j : Fin S) (hp : g srcRoot = .ptr p) (n : p ∉ f) :
    (Step.write srcRoot i j).exec ⟨g,cell p row ∪ f⟩ =
      some ⟨g,cell p (Function.update row i (g j)) ∪ f⟩ := by
  have h : (cell p row).lookup p = some row := Finmap.lookup_singleton_eq
  have ex := Step.exec_write srcRoot i j (s := ⟨g,cell p row ∪ f⟩) hp (lookup_union_owned h)
  simpa only [rows_insert_union n,cell,Finmap.insert_singleton_eq] using ex

theorem readCell (i : Fin 10) (j : Fin S) (hp : g srcRoot = .ptr p) :
    (Step.read srcRoot i j).exec ⟨g,cell p row ∪ f⟩ =
      some ⟨Function.update g j (row i),cell p row ∪ f⟩ :=
  Step.exec_read _ _ _ hp (lookup_union_owned (show (cell p row).lookup p = some row from
    Finmap.lookup_singleton_eq))

theorem stashLeaf_exec (hh : s.heap = cell p row ∪ f) (hp : s.reg srcRoot = .ptr p) (n : p ∉ f) :
    ∃ t u, stashLeaf.exec s = some t ∧ t.heap = cell p u ∪ f ∧
      Stashed s u ∧ u 4 = s.reg (lo reg4) ∧ u 5 = s.reg (lo reg9) ∧ u 6 = s.reg (lo reg10) ∧
      t.reg srcRoot = .ptr p ∧ t.reg accRoot = s.reg accRoot ∧ t.reg accItem = s.reg accItem ∧
      t.reg srcItem = s.reg (lo reg6) ∧ t.reg stopReg = s.reg srcItem := by
  cases s with | mk g h =>
  dsimp only at hh hp; subst h
  have e := writeCell (row := row) 0 24 hp n
  refine ⟨_,_,Step.exec_seq e (Step.exec_seq (writeCell _ _ hp n)
    (Step.exec_seq (writeCell _ _ hp n) (Step.exec_seq (writeCell _ _ hp n)
    (Step.exec_seq (writeCell _ _ hp n) (Step.exec_seq (writeCell _ _ hp n)
    (Step.exec_seq (writeCell _ _ hp n) (Step.exec_seq (Step.exec_copy _ _ _) (Step.exec_copy _ _ _)))))))),
    rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,hp,rfl,rfl,rfl,rfl⟩

theorem swapLeaf_exec (hh : s.heap = cell p row ∪ f) (hp : s.reg srcRoot = .ptr p) (n : p ∉ f) :
    ∃ t, swapLeaf.exec s = some t ∧ t.heap = cell p (Function.update row 7 (s.reg accRoot)) ∪ f ∧
      t.reg srcRoot = .ptr p ∧ t.reg accRoot = row 4 ∧ t.reg accItem = row 5 ∧
      t.reg srcItem = row 6 ∧ t.reg stopReg = s.reg stopReg := by
  cases s with | mk g h =>
  dsimp only at hh hp; subst h
  have e := writeCell (row := row) 7 accRoot hp n
  refine ⟨_,Step.exec_seq e (Step.exec_seq (readCell _ _ hp)
    (Step.exec_seq (readCell _ _ ?_) (readCell _ _ ?_))),rfl,hp,rfl,rfl,rfl,rfl⟩ <;> exact hp

theorem freeCell (hp : g srcRoot = .ptr p) (n : p ∉ f) :
    (Step.free srcRoot).exec ⟨g,cell p row ∪ f⟩ = some ⟨g,f⟩ := by
  have ex := Step.exec_free srcRoot (s := ⟨g,cell p row ∪ f⟩) hp
    (Finmap.mem_union.mpr (.inl (cell_mem.mpr rfl)))
  have he : (cell p row).erase p = ∅ := noRows (by
    ext i; simp [Finmap.keys_erase,Finmap.mem_keys,cell_mem])
  simpa only [rows_erase_union n,he,Finmap.empty_union] using ex

theorem freeLeaf_exec {u : Mem} (hh : u.heap = cell p row ∪ f) (hp : u.reg srcRoot = .ptr p)
    (n : p ∉ f) (st : Stashed s row) :
    ∃ t, freeLeaf.exec u = some t ∧ t.heap = f ∧ t.reg srcRoot = row 7 ∧
      t.reg accRoot = u.reg accRoot ∧ Preserved s t := by
  cases u with | mk g h =>
  dsimp only at hh hp; subst h
  have e := readCell (row := row) (f := f) 0 24 hp
  refine ⟨_,Step.exec_seq e (Step.exec_seq (readCell _ _ ?_) (Step.exec_seq (readCell _ _ ?_)
    (Step.exec_seq (readCell _ _ ?_) (Step.exec_seq (readCell _ _ ?_)
    (Step.exec_seq (freeCell ?_ n) (Step.exec_copy _ _ _)))))),
    rfl,rfl,rfl,⟨st.a,st.b,st.c,st.d⟩⟩ <;> exact hp
