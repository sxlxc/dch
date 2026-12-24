module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Spine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- Only unlink the end item. Its node may subsequently be released by repair. -/
def unlinkEnd : Step R 10 :=
  Step.seqList [.read rItem prevField reg19, .read rItem nextField reg20,
    .ifEq reg19 rItem .skip (.write reg19 nextField reg20)]

def detachStep : Step R 10 :=
  .seq (.clear rNull) (.seq (.read rItem parentField reg5) (.seq (.read reg5 child0Field reg19)
    (.seq (.seq unlinkEnd (.copy rItem reg6)) removeFromLeafStep)))

def cell (x : ℕ) (r : Record) : Rows := Finmap.singleton x r

theorem cell_mem {x y : ℕ} {r : Record} : x ∈ cell y r ↔ x = y := Finmap.mem_singleton ..

theorem end_unlink {g : Reg} {x : ℕ} {a f b : Rows} {r : Record} {pr : Word}
    (gx : g rItem = .ptr x) (gn : g rNull = .nil)
    (hl : a.lookup x = some r) (hn : r nextField = .nil)
    (hd : a.Disjoint f) (db : b.Disjoint f) (hk : b.keys = a.keys.erase x)
    (ex : (dllUnlinkFreeStep rItem reg19 reg20).exec ⟨g, a ∪ f⟩ =
      some ⟨Function.update (Function.update g reg19 pr) reg20 .nil, b ∪ f⟩) :
    let c := cell x r
    unlinkEnd.exec ⟨g, a ∪ f⟩ =
      some ⟨Function.update (Function.update g reg19 pr) reg20 .nil, b ∪ (c ∪ f)⟩ ∧
    b.Disjoint (c ∪ f) ∧ c.Disjoint f := by
  let c := cell x r
  have dc : c.Disjoint f := by
    intro i hi
    rw [cell_mem] at hi
    subst i
    exact hd x (Finmap.mem_of_lookup_eq_some hl)
  have dbc : b.Disjoint c := by
    intro i hi hi'
    rw [cell_mem] at hi'
    subst i
    have hm := Finmap.mem_keys.mpr hi
    rw [hk] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  refine ⟨?_, (Finmap.disjoint_union_right ..).mpr ⟨dbc, db⟩, dc⟩
  let g1 := Function.update g reg19 (r prevField)
  let g2 := Function.update g1 reg20 .nil
  have h1 : (Step.read rItem prevField reg19).exec ⟨g, a ∪ f⟩ = some ⟨g1, a ∪ f⟩ :=
    Step.exec_read _ _ _ gx (lookup_union_owned hl)
  have h2 : (Step.read rItem nextField reg20).exec ⟨g1, a ∪ f⟩ = some ⟨g2, a ∪ f⟩ := by
    have e := Step.exec_read rItem nextField reg20 (s := ⟨g1, a ∪ f⟩)
      (by change g1 rItem = _; unfold g1; rw [Function.update_of_ne (by decide)]; exact gx)
      (lookup_union_owned hl)
    rw [hn] at e
    exact e
  have hp : g2 rItem = .ptr x := by
    unfold g2 g1; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), gx]
  have hz : g2 reg20 = g2 rNull := by
    unfold g2 g1; rw [Function.update_self, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), gn]
  let act : Step R 10 := .ifEq reg19 rItem .skip (.write reg19 nextField reg20)
  have exec : (Step.seq act (.free rItem)).exec ⟨g2, a ∪ f⟩ =
      some ⟨Function.update (Function.update g reg19 pr) reg20 .nil, b ∪ f⟩ := by
    unfold dllUnlinkFreeStep at ex
    simp only [Step.seqList] at ex
    rw [Step.exec, h1, Option.bind_some, Step.exec, h2, Option.bind_some] at ex
    by_cases eq : g2 reg19 = g2 rItem
    · simpa only [act, Step.exec, eq, hz, ↓reduceIte, Option.bind_some] using ex
    · simp only [act, Step.exec, eq, ↓reduceIte, hz] at ex ⊢
      cases hreg : g2 reg19 <;> simp [hreg] at ex ⊢
      rename_i y
      cases hy : (a ∪ f).lookup y <;> simp [hy, hz] at ex ⊢
      exact ex
  have actOk : ∃ d : Rows, act.exec ⟨g2, a ∪ f⟩ = some ⟨g2, d⟩ ∧ d.lookup x = some r := by
    by_cases eq : g2 reg19 = g2 rItem
    · exact ⟨_, Step.exec_ifEq_true eq rfl, lookup_union_owned hl⟩
    simp only [Step.exec, act, eq, ↓reduceIte] at exec
    cases hreg : g2 reg19 <;> simp [hreg] at exec
    rename_i y
    cases hy : (a ∪ f).lookup y <;> simp [hy] at exec
    rename_i row
    have ne : x ≠ y := by intro e; apply eq; rw [hreg, hp, e]
    exact ⟨_, Step.exec_ifEq_false eq (Step.exec_write _ _ _ hreg hy),
      (Finmap.lookup_insert_of_ne _ ne).trans (lookup_union_owned hl)⟩
  obtain ⟨d, ha, hx⟩ := actOk
  have hf := Step.exec_free rItem (s := ⟨g2, d⟩) hp (Finmap.mem_of_lookup_eq_some hx)
  have he := Option.some.inj ((Step.exec_seq ha hf).symm.trans exec)
  have rg := congrArg Store.reg he
  have dh : d.erase x = b ∪ f := congrArg Store.heap he
  have hh : d = b ∪ (c ∪ f) := by
    rw [Finmap.union_comm_of_disjoint dc, ← Finmap.union_assoc, ← dh]
    exact (Finmap.erase_union_singleton _ _ _ hx).symm
  have endEx := Step.exec_seq h1 (Step.exec_seq h2 ha)
  change g2 = _ at rg
  rw [hh, rg] at endEx
  exact endEx
