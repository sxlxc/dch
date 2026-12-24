module

public import DCH.Hull.ChartGrowthDelete
import Mathlib.Tactic

/-! Current-size edits for both operations. The inner index is available
at return from either arm of the deletion threshold test. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D} {X : Index hp}

namespace Editor
variable (P : Editor X K)

def invariant : Rep (K+4) 6 := fun B cr m =>
  ∃ (e : Rebuild.Epoch) (v : ℕ), P.state B e.history v m.base ∧ B.card=e.live ∧ cr=P.balance e v

theorem indexed {B cr m} (h : P.invariant B cr m) :
    Indexed X (Fin.castAdd 4 P.root) B m := by
  obtain ⟨e,v,rep,count,_⟩ := h
  obtain ⟨a,ok,closed,at_⟩ := P.query rep
  exact ⟨a,e.history,ok,count.symm ▸ e.density,closed,at_⟩

def edit (er : Bool) : Routine (9+(K+4)) 6 := if er then P.delete else P.add.bank 4

theorem edits : Edits X (Fin.castAdd 4 P.root) P.edit P.invariant P.rate := by
  constructor
  · exact ⟨_,⟨0,0,le_rfl,le_rfl⟩,0,P.empty,rfl,rfl⟩
  · rintro B cr m ⟨e,v,ok,count,_⟩ _
    rw [count]
    exact (P.size ok).trans ((Nat.le_add_right ..).trans (P.peak e))
  rintro er p B cr s owned frame heap dis ⟨e,v,ready,count,rfl⟩ _ legal arg
  let a : Buffer K := s
  have valid : P.state B e.history v ⟨a.base.extra,owned⟩ := ready
  have input : Argument a.base p := arg
  cases er
  · have fresh : p∉B := legal
    obtain ⟨t,h,c,k,go,eq,sep_,rep,pay⟩ := P.insert a.base heap dis valid p fresh input
    have run := P.add.bank_runs a.extra go
    rw [Store.extend_base] at run
    have next_ : P.invariant (Insert.insert p B) (P.balance e.insert c)
        ⟨Store.extra (K:=K+4) (R:=9) (t.extend a.extra),h⟩ := by
      refine ⟨e.insert,c,?_,?_,rfl⟩
      · change P.state _ _ _ ⟨(Store.base (K:=4) (t.extend a.extra)).extra,h⟩
        rw [Store.base_extend];exact rep
      · rw [Finset.card_insert_of_notMem fresh,count];rfl
    refine ⟨t.extend a.extra,h,_,k,run.mono le_rfl ?_,eq,sep_,next_,P.indexed next_,?_⟩
    · rw [count]
      exact Nat.add_le_add_right ((Nat.le_add_right ..).trans (P.peak e)) _
    · rw [count]; exact P.price_add e pay
  · have present : p∈B := legal
    obtain ⟨t,h,c,k,go,eq,sep_,rep,pay⟩ := P.delete_runs a e heap dis valid count p present input
    have next_ : P.invariant (B.erase p) (P.balance e.delete c) ⟨Store.extra (K:=K+4) (R:=9) t,h⟩ := by
      refine ⟨e.delete,c,rep,?_,rfl⟩
      rw [Finset.card_erase_of_mem present,count]
      simp only [Rebuild.Epoch.delete]
      split <;> rfl
    exact ⟨t,h,_,k,go,eq,sep_,next_,P.indexed next_,by rw [count];exact pay⟩

end Editor

end DCH.Primal.Physical.ChartIndex.Growth
