module

public import DCH.Hull.ChartSlotStore
public import DCH.Parametric.StageLayout
import Mathlib.Tactic

/-! Match physical payloads against the functional block cache,
chunk trees and ownership lists. The deletion updates at most one
triple of roots. Even that slot keeps its historical owner list. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer Catalog
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j : ℕ} {m k : Rows 6} {ids : List ℕ} {d : Table (epochHeight j)}
  {stack count : Word} {a : Tagged hs hp j}

theorem erase_held (a : Tagged hs hp j) (p : Point) (big live) :
    let f := a.data.frame
    let b := (a.erase p big live).ret.data.frame
    b.epoch.head.directory.handles=f.epoch.head.directory.handles ∧
    ∀r,r≠target a p live →
      b.epoch.head.blocks.get r=f.epoch.head.blocks.get r ∧ b.chunks.get r=f.chunks.get r := by
  let found := checkedRun (a.data.hit p) (a.data.LiveHit p) (a.data.actual_hit p live)
  let i := found.ret.1.1
  let c := found.ret.1.2
  let f := a.data.frame
  let z := f.erase i c found.ret.2.1 found.ret.2.2.1 big Rebuild.logBudget_mono
  obtain ⟨raw,ident,_⟩ := remove_origin hs f.store (rankBudget j) f.epoch.valid.2.2
    i z.data z.returned
  have eq : z.data.primary.head=z.after.epoch.head := ident.trans (congrArg Catalog.Store.head z.updated)
  have killed := head_kill hs f.epoch.head f.epoch.valid.2.2 i z.data.primary raw
  rw [eq] at killed
  refine ⟨?_,?_⟩
  · change z.after.epoch.head.directory.handles=_
    rw [killed];rfl
  intro r ne
  refine ⟨(erase_order a p big live).2.2 r ne,?_⟩
  have tree := erase_layout hs f.store (rankBudget j) f.epoch.valid.2.2 i z.data z.returned r
  rw [z.updated,z.slot,ite_eq_right (show r≠c.slot from ne)] at tree
  exact tree

theorem Stored.after_erase (p : Point) (big live) {v : Payload}
    (ok : Stored (a.erase p big live).ret d ids m k stack count (target a p live) v)
    {roots : Route (epochHeight j) → Payload}
    (before : Payload.Scattered roots d m a.data.frame.epoch.head.ranks.flatten) :
    Payload.Scattered (Function.update roots (target a p live) v) d k
      (a.erase p big live).ret.data.frame.epoch.head.ranks.flatten := by
  have order := (erase_order a p big live).1
  have all_ := ok.schedule.rank.names
  rw [order] at all_ ⊢
  exact ok.scatter all_ (fun _ mem _ => before _ mem) (all_ _ (target_active a p live))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
