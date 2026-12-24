module

public import DCH.IntervalTree.SplitCosts
import Mathlib.Tactic

/-! The all-real exception at a root split is paid only on height
increases. The complete history includes physically emitted split
records at every height, including cascades spanning multiple levels. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree BTree.Addressed Kinetic
open scoped Classical

def rootVisits (root : Option ℕ) (es : List Addressed.Event) : ℕ :=
  root.elim 0 (fun u => (es.map Event.old).count u)

theorem root_grows {g} (s : Addressed.State) (v : s.Valid g) (x : ℝ) :
    s.root.forget.height + rootVisits (RootAddr s.root) (Addressed.add g x s).ret.2 ≤ (Addressed.add g x s).ret.1.root.forget.height := by
  cases s with | mk rt f =>
    cases rt with
    | empty => exact le_rfl
    | live h t =>
      cases h with
      | zero =>
        by_cases eq : x=t.2 <;> by_cases lt : x<t.2 <;> simp [Addressed.add,grow,eq,lt,rootVisits,RootAddr,Addressed.Root.forget,Cached.Root.height]
      | succ h =>
        let c := (Directory.seek x t.2.dir []).ret
        let z := (grow g x t.1 (f+1) h c.entry.data).ret
        let up := (t.2.repair g c (z.result.map (entry h))).ret
        have notBelow : t.1 ∉ z.events.map Event.old := fun hit =>
          (List.nodup_cons.mp v.2.1).1 (List.mem_flatMap.mpr ⟨c.entry,focused h t x,event_scope _ _ _ _ _ _ _ hit⟩)
        have zero := List.count_eq_zero.mpr notBelow
        simp only [Addressed.add,grow,RootAddr,Addressed.id,rootVisits,Option.elim_some,Addressed.Root.forget,Cached.Root.height]
        rw [show (Directory.seek x t.2.dir []).ret=c from rfl,show (grow g x t.1 (f+1) h c.entry.data).ret=z from rfl,show (t.2.repair g c (z.result.map (entry h))).ret=up from rfl]
        cases up with
        | one a => simp [attach,zero]
        | two a b => simp [attach,zero]

theorem price_nonzero {g h k : ℕ} (hg : 2≤g) (pos : 0<h) (hk : 0<k) : 1≤splitPrice g h k := by
  match k with
  | 0 => omega
  | 1 | 2 | 3 | k+4 => change 0 < _; simp only [splitPrice]; positivity

theorem units_bound {g h} (hg : 2≤g) (pos : 0<h) (b : ℕ) (r : Option ℕ) (es : List Event)
    (events : ∀ e ∈ es, 0<e.height) :
    (es.map (splitUnits g h b r)).sum ≤ 65537*(es.map (fun e => splitPrice g h e.height)).sum + rootVisits r es*(b*(2*(2*h))) := by
  induction es with
  | nil => cases r <;> simp [rootVisits]
  | cons e es ih =>
    have last := ih (fun a hm => events a (List.mem_cons_of_mem _ hm))
    have one := price_nonzero hg pos (events e List.mem_cons_self)
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    cases r with
    | none => simp only [rootVisits,Option.elim_none,Nat.zero_mul,Nat.add_zero] at last; simpa [splitUnits,rootVisits] using (by omega : 65536*splitPrice g h e.height+1+(es.map (splitUnits g h b none)).sum ≤ 65537*splitPrice g h e.height+65537*(es.map (fun e => splitPrice g h e.height)).sum)
    | some u =>
      by_cases hit : u=e.old
      · subst u
        rw [show rootVisits (some e.old) (e::es)=rootVisits (some e.old) es+1 by simp [rootVisits],Nat.add_one_mul (rootVisits (some e.old) es) (b*(2*(2*h)))]
        rw [show splitUnits g h b (some e.old) e=65536*splitPrice g h e.height+1+b*(2*(2*h)) by simp [splitUnits]]
        omega
      · have miss := Ne.symm hit
        rw [show rootVisits (some u) (e::es)=rootVisits (some u) es by simp [rootVisits,miss]]
        rw [show splitUnits g h b (some u) e=65536*splitPrice g h e.height+1 by simp [splitUnits,hit]]
        omega

def unitsHistory (g h blocks : ℕ) : List ℝ → ℕ
  | [] => 0
  | x::xs => let s := (Addressed.run g xs).ret
             ((Addressed.add g x s).ret.2.map (splitUnits g h blocks (RootAddr s.root))).sum + unitsHistory g h blocks xs

theorem history_work {g h} (hg : 2≤g) (pos : 0<h) (b : ℕ) (xs : List ℝ) :
    unitsHistory g h b xs ≤ 65537*((Addressed.run g xs).ret.root.forget.keys.length*(14*h+2))+
        (Addressed.run g xs).ret.root.forget.height*(b*(2*(2*h))) := by
  let P := fun e : Event => splitPrice g h e.height
  have bound (ys : List ℝ) : unitsHistory g h b ys ≤ 65537*((splitHistory g ys).map P).sum+
      (Addressed.run g ys).ret.root.forget.height*(b*(2*(2*h))) := by
    induction ys with
    | nil => simp [unitsHistory,splitHistory,Addressed.run,Addressed.empty,Addressed.Root.forget,Cached.Root.height]
    | cons x ys ih =>
      let s := (Addressed.run g ys).ret
      let es := (Addressed.add g x s).ret.2
      have visits := root_grows s (run_ok hg ys).1 x
      have per := units_bound hg pos b (RootAddr s.root) es (add_positive g x s)
      have term := Nat.mul_le_mul_right (b*(2*(2*h))) visits
      change (es.map _).sum+unitsHistory g h b ys ≤ 65537*(((es++splitHistory g ys).map P).sum)+_
      simp only [List.map_append,List.sum_append,Nat.mul_add]
      change _ ≤ (Addressed.add g x s).ret.1.root.forget.height*(b*(2*(2*h))) at term
      rw [Nat.add_mul] at term
      change s.root.forget.height*(b*(2*(2*h)))+rootVisits (RootAddr s.root) es*(b*(2*(2*h)))≤_ at term
      change unitsHistory g h b ys ≤ 65537*((splitHistory g ys).map P).sum+s.root.forget.height*(b*(2*(2*h))) at ih
      change _ ≤ 65537*(es.map P).sum+rootVisits (RootAddr s.root) es*(b*(2*(2*h))) at per
      change (es.map (splitUnits g h b (RootAddr s.root))).sum+unitsHistory g h b ys ≤ 65537*(es.map P).sum+65537*((splitHistory g ys).map P).sum+(Addressed.add g x s).ret.1.root.forget.height*(b*(2*(2*h)))
      omega
  exact (bound xs).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 65537 (split_work hg h xs)) _)

end DCH.IntervalTree.Maintenance
