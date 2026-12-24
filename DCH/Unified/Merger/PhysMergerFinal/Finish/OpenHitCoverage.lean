module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitLog
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexRetained
import Mathlib.Tactic

/-! A reverse-hit journal identifies live destinations and exactly the requests to forget. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
open PointerMachine DisjointCore DisjointCoreBack
open scoped Classical

def marks (book : Journal) (i : ℕ) (w : Word) : Prop :=
  ∃ a, (entry book a).2.1 = .ptr i ∧ (entry book a).1 = w

structure Coverage (book : Journal) (M : Layout) (x : Data)
    (src stock : Bool → List SiteData) : Prop where
  route : ∀ a, entry book a = blank ∨ ∃ d s, s ∈ HitBalance.slots x d ∧
    (entry book a).2.1 = .ptr (address M s) ∧
    (entry book a).2.2 = TieBookWrapper.bit (M.cut (address M s))
  origin : ∀ a, (entryOrigin book a).2.1 = .nil ∨
    ∃ v ∈ x.all, (entryOrigin book a).2.1 = .ptr (M.index v)
  filter : ∀ d s, s ∈ HitBalance.slots x d →
    ((requests names (src (!d)) (address names s)).filter
      (fun w => decide (¬marks book (address M s) w))).Perm
      (requests names (stock (!d)) (address names s))
  erase : ∀ d z, z ∈ src d → ∀ e, (z.endAt e).kind = .established →
    ∀ v ∈ x.all, (z.endAt e).vertex.addr = v.addr →
      ((∃ a, (entryOrigin book a).2.1 = .ptr (M.index v) ∧
        (entryOrigin book a).1 = .ptr z.addr) ↔ z ∉ stock d)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Indexing.Old
