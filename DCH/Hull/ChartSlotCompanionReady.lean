module

public import DCH.Hull.ChartSlotCompanionGrowing
import Mathlib.Tactic

/-! Restore the next payload, retaining all other records. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

/-- Projected payload after the temporary links have been consumed. -/
def Pending (h : Rows 9) (z : ℕ) (xs : Links) (i : ℕ) (v : Fields) : Prop :=
  (h.lookup i=some (low v) ∧ i∉xs.map Prod.fst) ∨
    ∃b w,h.lookup i=some (mask v z b) ∧ h.lookup b=some (highPart v i w) ∧ (i,b)∈xs

structure Ready (H : Rows 11) (h : Rows 9) (z : ℕ) (w : Word) (xs : Links) : Prop where
  stack : Stack h w xs
  unique : (xs.map Prod.fst).Nodup
  apart : ∀i b,(i,b)∈xs → i∈H ∧ b∉H
  at_ : ∀i v,H.lookup i=some v → Pending h z xs i v

theorem Layout.ready (ok : Layout H h z w xs) : Ready H h z w xs := by
  refine ⟨ok.stack,ok.unique,fun i b m => ⟨(ok.apart i b m).1,(ok.apart i b m).2.2⟩,?_⟩
  intro i v rd
  cases ok.at_ i v rd with
  | plain rd _ _ off => exact .inl ⟨rd,off⟩
  | split rd other in_ => exact .inr ⟨_,_,rd,other,in_⟩

theorem Ready.pop (ok : Ready H h z w ((i,b)::xs)) :
    ∃v u,w=.ptr b ∧ h.lookup i=some (mask v z b) ∧ h.lookup b=some (highPart v i u) ∧
      Ready H (h.insert i (low v)) z u xs := by
  have key := (ok.apart _ _ List.mem_cons_self).1
  have off : i∉xs.map Prod.fst := (List.nodup_cons.mp ok.unique).1
  have away (j c) (hit : (j,c)∈xs) : c≠i := by
    rintro rfl
    exact (ok.apart _ _ (List.mem_cons_of_mem _ hit)).2 key
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp key
  obtain impossible|⟨c,u,first,second,here⟩ := ok.at_ _ _ rd
  · exact (impossible.2 (by simp)).elim
  rcases List.mem_cons.mp here with eq|mem
  · cases eq
    have top : w=.ptr b ∧ Stack h u xs := by
      cases ok.stack with
      | cons rd' _ tail =>
        cases Option.some.inj (rd'.symm.trans second)
        exact ⟨rfl,tail⟩
    refine ⟨v,u,top.1,first,second,⟨top.2.same ?_,(List.nodup_cons.mp ok.unique).2,
      fun i b m => ok.apart i b (.tail _ m),?_⟩⟩
    · intro j c m r read
      exact ⟨r,by rw [Finmap.lookup_insert_of_ne _ (away _ _ m),read],rfl,rfl⟩
    intro j a read
    by_cases e : j=i
    · subst j;cases Option.some.inj (read.symm.trans rd);exact .inl ⟨by simp,off⟩
    obtain ⟨hit,n⟩|⟨c,v,one,two,m⟩ := ok.at_ _ _ read
    · exact .inl ⟨by rw [Finmap.lookup_insert_of_ne _ e,hit],fun m => n (.tail _ m)⟩
    have sub := (List.mem_cons.mp m).resolve_left (fun p => e (congrArg Prod.fst p))
    exact .inr ⟨c,v,by rw [Finmap.lookup_insert_of_ne _ e,one],
      by rw [Finmap.lookup_insert_of_ne _ (away _ _ sub),two],sub⟩
  · exact (off (List.mem_map.mpr ⟨_,mem,rfl⟩)).elim

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
