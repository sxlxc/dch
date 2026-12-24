module

public import DCH.Merger.ReversePatchRelink
public import DCH.Merger.ReversePatchDrain
import Mathlib.Tactic

/-! A splicing primitive at a pair of fingers. The retired tape is a log of reads. The install loop consumes just the newly emitted handles. No argument of the program names either exterior list. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Cslib.Algorithms.Lean
open scoped Classical

namespace Links

variable {a b i j l r : Ref} {x y : Slot} {xs ys zs : Tape} {g h : Store} {t : ℕ}


variable {old fresh : Tape}

def Run (g : Store) (l r : Ref) (fresh : Tape) (h : Store) (old : Tape) (work : ℕ) : Prop :=
  ∃ mid t, Drain g (g.next l) r mid old t ∧
    (∀i∈refs fresh,mid.payload i=none) ∧
    h=(insert mid l r fresh).ret ∧ work=1+t+(insert mid l r fresh).time

theorem Run.cost (run : Run g l r fresh h old t) :
    t=5*old.length+12*fresh.length+6 := by
  obtain ⟨mid,bill,drain,_,_,rfl⟩ := run
  rw [insert_time,drain.frame.2.2]
  omega

theorem holds_after (start : Valid g (xs++(old++zs)))
    (released : ∀i,h.payload i=if i∈refs old then none else g.payload i) :
    Holds h (xs++zs) := by
  have part := pieces start.unique
  intro i x
  rw [released]
  by_cases key : i∈refs old
  · simp only [key,↓reduceIte]
    refine iff_of_false (by simp) ?_
    rintro ⟨m,rfl⟩
    apply part.off _ key
    unfold refs
    rw [←List.map_append]
    exact List.mem_map_of_mem m
  · simp only [key,↓reduceIte,start.live]
    simp only [List.mem_append]
    have off : i=ref x → x∉old := fun eq h => key (eq.symm ▸ List.mem_map_of_mem h)
    tauto

theorem execute (start : Valid g (xs++(old++zs)))
    (unique : (refs (xs++(fresh++zs))).Nodup) :
    ∃h t, Run g (last none xs) (first zs none) fresh h old t ∧ Valid h (xs++(fresh++zs)) := by
  have prior := pieces start.unique
  have next := pieces unique
  have path := (divide start.chain).2.1
  have ok (x : Slot) (m : x∈old) : g.payload (ref x)=some x :=
    (start.live _ _).mpr ⟨List.mem_append_right _ (List.mem_append_left _ m),rfl⟩
  obtain ⟨mid,bill,d,freed⟩ := drain path prior.middle prior.high_off ok
  have after := holds_after start freed
  have clear (i) (m : i∈refs fresh) : mid.payload i=none := by
    cases e : mid.payload i with
    | none => rfl
    | some x =>
      obtain ⟨ext,rfl⟩ := (after _ _).mp e
      apply False.elim
      apply next.off _ m
      unfold refs
      rw [←List.map_append]
      exact List.mem_map_of_mem ext
  have chain : Path mid none (xs++(old++zs)) none :=
    start.chain.same (fun _ _ => congrFun d.frame.1 _) (fun _ _ => congrFun d.frame.2.1 _)
  exact ⟨_,_,⟨mid,bill,d,clear,rfl,rfl⟩,⟨unique,holds_insert after next,relink chain next⟩⟩

def Splice (g h : Store) (before after : Tape) (used work : ℕ) :=
  ∃ c : Cut,before=c.before ∧ after=c.after ∧ c.fresh.length≤used ∧
    Run g (last none c.front) (first c.back none) c.fresh h c.old work

theorem splice (start : Valid g xs) (endpoints : (refs ys).Nodup)
    (change : Change xs ys t) :
    ∃h work,Splice g h xs ys t work ∧ Valid h ys := by
  obtain ⟨c,rfl,rfl,h⟩ := change
  obtain ⟨s,w,run,ok⟩ := execute (xs:=c.front) (old:=c.old) (zs:=c.back) (fresh:=c.fresh) start endpoints
  exact ⟨s,w,⟨c,rfl,rfl,h,run⟩,ok⟩

theorem Splice.paid {used : ℕ} (run : Splice g h xs ys used t) :
    t+5*ys.length≤5*xs.length+17*used+6 := by
  obtain ⟨c,rfl,rfl,small,actual⟩ := run
  simp only [actual.cost,Cut.after,Cut.before,List.length_append]
  omega

end Links
end DCH.Merger.ReversePatch
