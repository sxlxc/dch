module

public import DCH.Unified.Merger.FingerTree24SplitJoin.PeelRoot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

namespace Band
variable {d : ℕ} {x y z v : Band d} {a b c f u : Rows}

theorem peel (side : Bool) {v : NTree (d+1)} {g : Reg}
    (h : (x ++ tree d v ++ z).Live a) (df : a.Disjoint f) (gr : g rRoot = .ptr v.rootAddr) :
    ∃ (e : RootParts side v) (b : Rows) (u : Reg),
      (peelRoot side).exec ⟨g,a ∪ f⟩ = some ⟨u,b ∪ f⟩ ∧ b.Disjoint f ∧
      (x ++ e.band ++ z).Live b ∧
      u rRoot = .ptr e.leftAddr ∧ u rKey = .ptr e.rightAddr ∧
      u rItem = .ptr e.sep.addr ∧ u rNull = .nil ∧ (u reg6 = .nil ↔ e.height = d) := by
  obtain ⟨b,u,ab,db,du,ob,ku⟩ := h.focus df
  obtain ⟨e,c,w,ex,dc,rep,io⟩ := peelRoot_exec side ob db gr
  obtain ⟨dc',cf⟩ := (Finmap.disjoint_union_right ..).mp dc
  have live := h.replace ab ((Finmap.disjoint_union_right ..).mp db).1 ob.keys ku rep dc'
  rw [← Finmap.union_assoc,← ab,← Finmap.union_assoc] at ex
  exact ⟨e,c ∪ u,w,ex,(Finmap.disjoint_union_left ..).mpr ⟨cf,du⟩,live,io⟩

end Band
