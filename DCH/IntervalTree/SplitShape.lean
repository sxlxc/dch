module

public import DCH.IntervalTree.LowCapacity
import Mathlib.Tactic

/-! One insertion visits a single path. Each split address and each
parent occur at most once. Every sibling is freshly allocated and each
split record names the actual pre-insertion subtree of its stated height. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Set

structure Shape (oldSites : List Site) (parent fresh : ℕ) (es : List Event) : Prop where
  oldUnique : (es.map Event.old).Nodup
  parentUnique : (es.map Event.parent).Nodup
  source : ∀ e ∈ es, ∃ z ∈ oldSites, z.addr=e.old ∧ z.height=e.height
  parents : ∀ e ∈ es, e.parent=parent ∨ ∃ z ∈ oldSites, z.addr=e.parent
  allocated : ∀ e ∈ es, fresh≤e.sibling

theorem grow_shape {g n h} (hg : 2≤g) (t : Tree h) (v : Valid g n h t) (p f : ℕ) (uniq : IsFresh f h t)
    (above : p ∉ labels h t) (x : ℝ) : Shape (sites h t) p f (grow g x p f h t).ret.events := by
  induction h generalizing n p f with
  | zero =>
    have empty : (grow g x p f 0 t).ret.events=[] := by by_cases eq : x=t.2 <;> by_cases lt : x<t.2 <;> simp [grow,eq,lt]
    rw [empty]; exact ⟨List.nodup_nil,List.nodup_nil,by simp,by simp,by simp⟩
  | succ h ih =>
    let c := (Directory.seek x t.2.dir []).ret.entry
    let z := (grow g x t.1 f h c.data).ret
    let up := (t.2.repair g (Directory.seek x t.2.dir []).ret (z.result.map (entry h))).ret
    have hc : c ∈ t.2.entries := focused h t x
    have lower : ∀ u ∈ labels h c.data, u ∈ labels (h+1) t := fun _ hu => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,hu⟩)
    have lowerSites : ∀ k ∈ sites h c.data, k ∈ sites (h+1) t := fun _ hu => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,hu⟩)
    have dif : t.1 ∉ labels h c.data := fun hit => (List.nodup_cons.mp uniq.1).1 (List.mem_flatMap.mpr ⟨c,hc,hit⟩)
    have below : Shape (sites h c.data) t.1 f z.events := ih c.data (child_valid t v c hc) t.1 f (child_fresh t uniq c hc) dif
    have source (e) (he : e ∈ z.events) : ∃ a ∈ sites (h+1) t, a.addr=e.old ∧ a.height=e.height := by
      obtain ⟨a,h,addr,level⟩ := below.source e he; exact ⟨a,lowerSites a h,addr,level⟩
    have parents (e) (he : e ∈ z.events) : ∃ a ∈ sites (h+1) t, a.addr=e.parent := by
      rcases below.parents e he with eq|⟨a,h,addr⟩
      · exact ⟨self (h+1) t,List.mem_cons_self,eq.symm⟩
      · exact ⟨a,lowerSites a h,addr⟩
    have notHere : t.1 ∉ z.events.map Event.old := fun hit => dif (event_scope _ _ _ _ _ _ _ hit)
    have notParent : p ∉ z.events.map Event.parent := by
      rintro hp; obtain ⟨e,he,eq⟩ := List.mem_map.mp hp
      obtain ⟨a,h,addr⟩ := parents e he
      apply above; rw [←sites_labels,←eq,←addr]; exact List.mem_map_of_mem h
    have fresh := (identity hg c.data (child_valid t v c hc) t.1 f x).1
    change Shape (sites (h+1) t) p f (attach t.1 p z up).events
    cases up with
    | one => exact ⟨below.oldUnique,below.parentUnique,source,fun e he => .inr (parents e he),below.allocated⟩
    | two l r =>
      refine ⟨List.nodup_cons.mpr ⟨notHere,below.oldUnique⟩,List.nodup_cons.mpr ⟨notParent,below.parentUnique⟩,?_,?_,?_⟩
      · intro e he; rcases List.mem_cons.mp he with rfl|sub
        · exact ⟨self (h+1) t,List.mem_cons_self,rfl,rfl⟩
        · exact source e sub
      · intro e he; rcases List.mem_cons.mp he with rfl|sub
        · exact .inl rfl
        · exact .inr (parents e sub)
      · intro e he; rcases List.mem_cons.mp he with rfl|sub
        · exact fresh
        · exact below.allocated e sub

theorem add_shape {g} (hg : 2≤g) (s : State) (v : s.Valid g) (x : ℝ) :
    Shape s.root.sites s.fresh (s.fresh+1) (add g x s).ret.2 := by
  cases s with | mk root n =>
    cases root with
    | empty => exact ⟨List.nodup_nil,List.nodup_nil,by simp [add],by simp [add],by simp [add]⟩
    | live h t =>
      have old := v.2.2
      exact grow_shape hg t v.1 n (n+1) ⟨v.2.1,fun k hk => (old k hk).trans (Nat.lt_succ_self _)⟩
        (fun member => (Nat.lt_irrefl n) (old n member)) x

theorem incoming {a b u v} (es : List Event) (miss : u ∉ es.map Event.sibling)
    (target : redirect a b es v=u) : v=u ∨ ∃ e ∈ es, e.parent=u ∧ a≤e.cut ∧ e.cut≤b := by
  induction es with
  | nil => exact .inl target
  | cons e es ih =>
    change e.apply a b (redirect a b es v)=u at target
    have rest := ih (fun m => miss (List.mem_cons_of_mem _ m))
    have stop (eq : redirect a b es v=u) : v=u ∨ ∃ f ∈ e::es, f.parent=u ∧ a≤f.cut ∧ f.cut≤b := by
      exact (rest eq).imp_right (fun ⟨f,m,p,l,r⟩ => ⟨f,List.mem_cons_of_mem _ m,p,l,r⟩)
    by_cases hit : redirect a b es v=e.old
    · rw [Event.apply,ite_eq_left hit] at target
      by_cases left : b<e.cut
      · exact stop (hit.trans (by simpa [Event.dest,left] using target))
      · by_cases right : e.cut<a
        · exact (miss ((by simpa [Event.dest,left,right] using target : e.sibling=u) ▸ List.mem_cons_self)).elim
        · exact Or.inr ⟨e,List.mem_cons_self,by simpa [Event.dest,left,right] using target,le_of_not_gt right,le_of_not_gt left⟩
    · apply stop; simpa [Event.apply,hit] using target

end DCH.IntervalTree.BTree.Addressed
