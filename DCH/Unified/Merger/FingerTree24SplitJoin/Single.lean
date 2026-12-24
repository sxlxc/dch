module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Join
public import DCH.Unified.Merger.FingerTree24SplitJoin.Front
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- Install a detached item in a singleton. Only the node is allocated. -/
def singleStep : Step R 10 :=
  Step.seqList [.alloc reg4, .write rItem prevField rItem, .write rItem nextField rNull,
    .write rItem parentField reg4, .write reg4 prevField reg4, .write reg4 parentField reg4,
    .write reg4 item0Field rItem]

theorem singleStep_exec {s : Store24} {c f : Rows} {m : Item} {host : ℕ}
    (hh : s.heap = c ∪ f) (d : c.Disjoint f) (kc : c.keys = {m.addr}) (ic : ItemStored c host m)
    (gm : s.reg rItem = .ptr m.addr) (gn : s.reg rNull = .nil) :
    ∃ t b p, singleStep.exec s = some t ∧ t.heap = b ∪ f ∧ b.Disjoint f ∧
      t.reg reg4 = .ptr p ∧ (∀ i, i ≠ reg4 → t.reg i = s.reg i) ∧
      Tree24Model p [m] 1 b := by
  cases s with | mk g heap =>
  dsimp only at hh gm gn; subst heap
  obtain ⟨row, lookup, _, c0, c1, c2, c3, low, high, pay⟩ := ic
  let p := (c ∪ f).keys.sup Nat.succ
  let g' := Function.update g reg4 (.ptr p)
  obtain ⟨alloc, fresh, nf, d0⟩ := exec_alloc_owned reg4 g c f d
  have ne : m.addr ≠ p := fun e => fresh (show p ∈ c from e ▸ Finmap.mem_of_lookup_eq_some lookup)
  have keep (i) (hi : i ≠ reg4) : g' i = g i := Function.update_of_ne hi _ _
  have gi := (keep rItem (by decide)).trans gm
  have gz := (keep rNull (by decide)).trans gn
  have gp : g' reg4 = .ptr p := Function.update_self ..
  let z : Record := fun _ => .nil
  let b0 := c.insert p z
  let r1 := Function.update row prevField (.ptr m.addr)
  let r2 := Function.update r1 nextField .nil
  let r3 := Function.update r2 parentField (.ptr p)
  let u1 := Function.update z prevField (.ptr p)
  let u2 := Function.update u1 parentField (.ptr p)
  let u3 := Function.update u2 item0Field (.ptr m.addr)
  let b1 := b0.insert m.addr r1
  let b2 := b1.insert m.addr r2
  let b3 := b2.insert m.addr r3
  let b4 := b3.insert p u1
  let b5 := b4.insert p u2
  let b6 := b5.insert p u3
  have nm : m.addr ∉ f := d _ (Finmap.mem_of_lookup_eq_some lookup)
  have d1 : b1.Disjoint f := rows_disjoint_insert_left d0 nm
  have d2 : b2.Disjoint f := rows_disjoint_insert_left d1 nm
  have d3 : b3.Disjoint f := rows_disjoint_insert_left d2 nm
  have d4 : b4.Disjoint f := rows_disjoint_insert_left d3 nf
  have d5 : b5.Disjoint f := rows_disjoint_insert_left d4 nf
  have d6 : b6.Disjoint f := rows_disjoint_insert_left d5 nf
  have h0 : b0.lookup m.addr = some row := (Finmap.lookup_insert_of_ne _ ne).trans lookup
  have h3 : b3.lookup p = some z := by
    unfold b3 b2 b1 b0
    rw [Finmap.lookup_insert_of_ne _ ne.symm, Finmap.lookup_insert_of_ne _ ne.symm,
      Finmap.lookup_insert_of_ne _ ne.symm, Finmap.lookup_insert]
  have e1 := exec_write_owned (f := prevField) (v := rItem) gi h0 d0
  have e2 := exec_write_owned (f := nextField) (v := rNull) gi (Finmap.lookup_insert _) d1
  have e3 := exec_write_owned (f := parentField) (v := reg4) gi (Finmap.lookup_insert _) d2
  have e4 := exec_write_owned (f := prevField) (v := reg4) gp h3 d3
  have e5 := exec_write_owned (f := parentField) (v := reg4) gp (Finmap.lookup_insert _) d4
  have e6 := exec_write_owned (f := item0Field) (v := rItem) gp (Finmap.lookup_insert _) d5
  rw [gi] at e1 e6
  rw [gz] at e2
  rw [gp] at e3 e4 e5
  have ex : singleStep.exec ⟨g, c ∪ f⟩ = some ⟨g', b6 ∪ f⟩ :=
    Step.exec_seq alloc (Step.exec_seq e1 (Step.exec_seq e2 (Step.exec_seq e3
      (Step.exec_seq e4 (Step.exec_seq e5 e6)))))
  have hm : b6.lookup m.addr = some r3 := by
    unfold b6 b5 b4 b3
    rw [Finmap.lookup_insert_of_ne _ ne, Finmap.lookup_insert_of_ne _ ne,
      Finmap.lookup_insert_of_ne _ ne, Finmap.lookup_insert]
  have hp : b6.lookup p = some u3 := Finmap.lookup_insert _
  let t : NTree 0 := ⟨p, [m], by simp, by simp⟩
  have key : b6.keys = insert p {m.addr} := by
    simp [b6,b5,b4,b3,b2,b1,b0, keys_insert_eq, kc]
  refine ⟨_, b6, p, ex, rfl, d6, gp, keep, 0, t, rfl, rfl, ?_, by simp, ?_, ?_, ?_, ?_, rfl⟩
  · simp [t, NTree.allAddrs, NTree.allItemAddrs, NTree.allNodeAddrs, NTree.nodeLevels,
      NTree.levelAt, NTree.inOrder, ne]
  · rw [key]; simp [t, NTree.allAddrs, NTree.allItemAddrs, NTree.allNodeAddrs, NTree.nodeLevels,
      NTree.levelAt, NTree.inOrder, Finset.pair_comm]
  · refine ⟨⟨u3, hp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    intro x hx
    have eq : x = m := List.mem_singleton.mp hx
    subst x
    exact ⟨r3, hm, rfl, c0, c1, c2, c3, low, high, pay⟩
  · intro i hi
    have : i = 0 := by simp [t, NTree.inOrder] at hi; omega
    subst i; exact ⟨r3, hm, rfl, rfl⟩
  · intro i hi j hj
    have : i = 0 := by omega
    subst i
    have : j = 0 := by simp [t, NTree.levelAt] at hj; omega
    subst j; exact ⟨u3, hp, rfl, rfl⟩
