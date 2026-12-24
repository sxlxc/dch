module

public import DCH.Hull.ChartTicketLocations
import Mathlib.Tactic

/-! The splice removes only the current primary address. The other
records still lead to their old physical rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {σ : Type} {opsM : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec opsM rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a : Tagged hs hp j} {v : Roster.Image a} {h k frame : Rows 6}
  {d e : TicketTree.Directory} {p : Point} {addr : Address → ℕ}

theorem erase_index (a : Tagged hs hp j) (p : Point) (big mem) :
    let z := a.erase p big mem
    z.ret.data.count=a.data.count ∧ z.ret.data.owners=a.data.owners ∧
    ∀ i,z.ret.data.frame.read i=
      if i=(TicketTree.target a p mem).val.1 then none else a.data.frame.read i := by
  let r := TicketTree.target a p mem
  exact ⟨(a.data.frame.erase r.val.1 r.val.2 r.property.1 r.property.2.1 big Rebuild.logBudget_mono).count,
    rfl,(a.data.frame.erase_read r.val.1 r.val.2 r.property.1 r.property.2.1 big Rebuild.logBudget_mono).2⟩

theorem Locations.erase (ok : Locations a v addr) (p : Point) (big mem)
    {z : Roster.Image (a.erase p big mem).ret}
    (order : z.live=v.live.erase (addr (TicketTree.target a p mem).val.1))
    (values : z.values=v.values) :
    Locations (a.erase p big mem).ret z addr := by
  obtain ⟨count,table,read⟩ := erase_index a p big mem
  constructor
  · intro q i entry
    rw [table] at entry
    rw [count];exact ok.below q i entry
  · intro i q entry
    rw [read] at entry
    split at entry
    · contradiction
    next ne =>
      obtain ⟨m,value⟩ := ok.read i q entry
      have diff : addr i≠addr (TicketTree.target a p mem).val.1 := by
        intro eq
        have same : q=p := value.symm.trans (eq ▸ (ok.hit p mem).2)
        rw [same] at entry
        exact ne (Option.some.inj ((a.data.names i p entry).symm.trans (TicketTree.named a p mem)))
      rw [order,values]
      exact ⟨(List.mem_erase_of_ne diff).mpr m,value⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
