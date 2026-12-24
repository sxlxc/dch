module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.Frame
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCoreBack MergerBands SymbolicCreate
open TieBookWrapper (Heap Split)
open scoped Classical

theorem RenewReady.reframe {d : Fin CreateRegs → Word} {w : Renew.Window} {a f g : Heap}
    (ready : Renew.Ready ⟨d,a ∪ f⟩ w f) (sep : a.Disjoint f) (sep' : a.Disjoint g)
    (sub : HeapSub f g) : Renew.Ready ⟨d,a ∪ g⟩ w g := by
  have cells : HeapSub (a ∪ f) (a ∪ g) := by
    intro i row lk
    by_cases m : i ∈ a
    · rwa [Finmap.lookup_union_left m, ← Finmap.lookup_union_left m (s₂ := f)]
    · rw [Finmap.lookup_union_right m] at lk ⊢
      exact sub _ _ lk
  obtain ⟨⟨b,hp,_,len,blocks⟩,⟨gs,gr,gp⟩,⟨ms,mr,mp⟩,⟨vs,vr,vp⟩,⟨ds,dr,dp⟩⟩ := ready
  change a ∪ f = b ∪ f at hp
  have eq : a = b := by
    apply Finmap.ext_lookup
    intro i
    by_cases m : i ∈ f
    · rw [Finmap.lookup_eq_none.mpr (fun n => sep _ n m)]
      exact (Finmap.lookup_eq_none.mpr (fun n => ‹b.Disjoint f› _ n m)).symm
    · have e := congrArg (Finmap.lookup i) hp
      rw [rows_union_comm sep, rows_union_comm ‹b.Disjoint f›,
        Finmap.lookup_union_right m, Finmap.lookup_union_right m] at e
      exact e
  subst b
  exact ⟨⟨a,rfl,sep',len,blocks⟩,⟨gs,gr,gp.mono sub cells⟩,⟨ms,mr,mp.mono sub cells⟩,
    ⟨vs,vr,vp.mono sub cells⟩,⟨ds,dr,dp.mono sub cells⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.BackChain
