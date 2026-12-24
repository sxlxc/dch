module

public import DCH.Hull.ChartSlotCompanionLayout
import Mathlib.Tactic

/-! Allocation and in-place writes preserve the companion list. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

variable {v' : Fields} {ys : Links}

theorem Pair.same (old : Pair h z xs i v)
    (carry : ∀b,(i,b)∈xs ↔ (i,b)∈ys) (here : k.lookup i=h.lookup i)
    (there : ∀b,(i,b)∈xs → k.lookup b=h.lookup b) : Pair k z ys i v := by
  cases old with
  | plain rd tag blank off =>
    refine .plain (here.trans rd) tag blank ?_
    intro hit
    obtain ⟨⟨i,b⟩,hb,rfl⟩ := List.mem_map.mp hit
    exact off (List.mem_map_of_mem ((carry _).mpr hb))
  | split rd hit now =>
    exact .split (here.trans rd) ((there _ now).trans hit) ((carry _).mp now)

theorem Layout.new (ok : Layout H h z w xs) (free : b∉h) :
    Layout (H.insert b (fun _ => .nil)) (h.insert b (fun _ => .nil)) z w xs := by
  have fresh : b∉H := fun hit => free (ok.sub hit)
  have ne : z≠b := fun eq => free (eq ▸ ok.tag)
  refine ⟨Finmap.mem_insert.mpr (.inr ok.tag),?_,ok.stack.same ?_,ok.unique,?_,?_⟩
  · exact fun hit => ok.away ((Finmap.mem_insert.mp hit).resolve_left ne)
  · intro i j pair r rd
    have miss : j≠b := fun eq => free (eq ▸ (ok.apart i j pair).2.1)
    exact ⟨r,(Finmap.lookup_insert_of_ne _ miss).trans rd,rfl,rfl⟩
  · intro i j pair
    obtain ⟨in_,alive,off⟩ := ok.apart i j pair
    have miss : j≠b := fun eq => free (eq ▸ alive)
    exact ⟨Finmap.mem_insert.mpr (.inr in_),Finmap.mem_insert.mpr (.inr alive),
      fun hit => off ((Finmap.mem_insert.mp hit).resolve_left miss)⟩
  intro i v rd
  by_cases eq : i=b
  · subst i
    rw [Finmap.lookup_insert] at rd
    obtain rfl := Option.some.inj rd
    refine .plain (Finmap.lookup_insert _) (by simp) ⟨rfl,rfl⟩ ?_
    intro hit
    obtain ⟨⟨i,j⟩,hb,rfl⟩ := List.mem_map.mp hit
    exact fresh (ok.apart i j hb).1
  rw [Finmap.lookup_insert_of_ne _ eq] at rd
  refine (ok.at_ _ _ rd).same (by simp) (Finmap.lookup_insert_of_ne _ eq) ?_
  intro j pair
  exact Finmap.lookup_insert_of_ne _ (fun eq => free (eq ▸ (ok.apart _ _ pair).2.1))

theorem Layout.update (ok : Layout H h z w xs) (in_ : i∈H)
    (after : Pair k z xs i v')
    (keys : h.keys⊆k.keys)
    (other : ∀j∈H,j≠i → k.lookup j=h.lookup j)
    (kept : ∀j b,(j,b)∈xs → j≠i → k.lookup b=h.lookup b)
    (links : ∀b,(i,b)∈xs → ∀r,h.lookup b=some r →
      ∃u,k.lookup b=some u ∧ u 4=r 4 ∧ u 5=r 5) :
    Layout (H.insert i v') k z w xs := by
  have same : (H.insert i v').keys=H.keys := by
    rw [keys_insert,Finset.insert_eq_of_mem in_]
  refine ⟨keys ok.tag,?_,ok.stack.same ?_,ok.unique,?_,?_⟩
  · change z∉(H.insert i v').keys
    rw [same];exact ok.away
  · intro j b pair r rd
    by_cases eq : j=i
    · subst j; exact links _ pair _ rd
    exact ⟨r,(kept _ _ pair eq).trans rd,rfl,rfl⟩
  · intro j b pair
    obtain ⟨live,side,off⟩ := ok.apart _ _ pair
    have ne : b≠i := fun eq => off (eq.symm ▸ in_)
    exact ⟨Finmap.mem_insert.mpr (.inr live),keys side,
      fun m => off ((Finmap.mem_insert.mp m).resolve_left ne)⟩
  intro j u rd
  by_cases eq : j=i
  · subst j; rw [Finmap.lookup_insert] at rd;obtain rfl := Option.some.inj rd;exact after
  rw [Finmap.lookup_insert_of_ne _ eq] at rd
  exact (ok.at_ _ _ rd).same (by simp) (other _ (Finmap.mem_of_lookup_eq_some rd) eq)
    (fun b pair => kept _ _ pair eq)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
