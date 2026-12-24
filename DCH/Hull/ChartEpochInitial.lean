module

public import DCH.Hull.ChartEpochHandoff
public import DCH.Hull.ChartTicketState
import Mathlib.Tactic

/-! Both the original null bank and a fresh level populated by the
doubling controller represent the empty ticket registry and roster. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  (hs : Merger.Spec ops rep φ C) {V : Type} {D : ℕ → ℕ} (hp : VerticalHeap V D)
  {K : ℕ} (W : Registry.Wiring K)

theorem empty_wiring (j : ℕ) (regs : Fin K → Word)
    (level : Header.Level (regs W.header.level) j)
    (blank : ∀i,i≠W.header.level → regs i=.nil) :
    W.Rep (Tagged.init hs hp j).ret ⟨regs,∅⟩ := by
  let v : Roster.Image (Tagged.init hs hp j).ret :=
    ⟨fun _ => (0,0),fun _ _ => .nil,[],[],rfl⟩
  let addr : Address → ℕ := fun _ => 0
  have bank (i : Fin 24) : regs (W.bank i)=.nil := blank _ (W.level i)
  refine ⟨v,addr,TicketTree.empty,?_,?_,?_⟩
  · refine ⟨level,.inl ⟨rfl,blank _ (Ne.symm W.distinct.level.1)⟩,?_,
      trivial,List.nodup_nil,?_,blank _ (Ne.symm W.distinct.level.2.1),
      blank _ (Ne.symm W.distinct.level.2.2)⟩
    · exact ⟨fun _ h => (List.not_mem_nil h).elim,trivial,List.nodup_nil⟩
    · simp [v,Arena.covered]
  · exact ⟨TicketTree.empty_at _,TicketTree.Unique.empty,TicketTree.matches_empty addr,
      fun _ h => (List.not_mem_nil h).elim,Roster.empty_locations hs hp j v addr⟩
  · exact TicketTree.Local.empty (bank 0) (bank 16) (bank 17)

theorem null_wiring :
    W.Rep (Tagged.init hs hp 256).ret ⟨fun _ => .nil,∅⟩ :=
  empty_wiring hs hp W _ _ (.inl ⟨rfl,rfl⟩) (fun _ _ => rfl)

theorem level_wiring (j : ℕ) :
    W.Rep (Tagged.init hs hp j).ret ⟨W.header.emptyRegs j,∅⟩ :=
  empty_wiring hs hp W _ _ (.inr (by simp [Header.emptyRegs]))
    (fun _ ne => by simp [Header.emptyRegs,ne])

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
