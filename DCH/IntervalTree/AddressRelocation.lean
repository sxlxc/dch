module

public import DCH.IntervalTree.Redirect
import Mathlib.Tactic

/-! Compose the page-split journal bottom up. Comparing an old chunk's
two endpoint keys with each affected cut recovers precisely its new LCA.
The proofs use the old endpoint leaves, including the permanent
sentinels, and the actual sequence of allocation and page repairs. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Cslib.Algorithms.Lean Set

theorem distinct_siblings {α β : Type*} (f : α → List β) (xs : List α) (nd : (xs.flatMap f).Nodup)
    {a c : α} (ha : a ∈ xs) (hc : c ∈ xs) (ne : a ≠ c) {u : β} (mem : u ∈ f a) : u ∉ f c := by
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨_,tail,apart⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp ha with rfl|a'
    · have c' := (List.mem_cons.mp hc).resolve_left (Ne.symm ne)
      exact fun line => apart _ mem _ (List.mem_flatMap.mpr ⟨_,c',line⟩) rfl
    rcases List.mem_cons.mp hc with rfl|c'
    · exact fun line => apart _ line _ (List.mem_flatMap.mpr ⟨_,a',mem⟩) rfl
    · exact ih tail a' c'

private theorem lift_child {a b : ℝ} {h} (old parent : ℕ) (z : Batch h) (ps : Growth (Store (Tree h)))
    {u : ℕ} {c : Child (Tree h)} (member : c ∈ ps.elems.flatMap Store.entries) (owner : Owner a b h c.data u) :
    ForestOwner a b (h+1) (attach old parent z ps).result parent u := by
  cases ps with
  | one q =>
    simp only [Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil] at member
    exact .inl ⟨_,List.mem_cons_self,.child _ c member owner⟩
  | two l r =>
    simp only [Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at member
    rcases member with left|right
    · exact .inl ⟨_,List.mem_cons_self,.child _ c left owner⟩
    · exact .inl ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,.child _ c right owner⟩

theorem relocate_owner {a b : ℝ} (ord : a≤b) {g n h} (hg : 2≤g) (t : Tree h) (wf : Valid g n h t)
    (parent fresh : ℕ) (uniq : IsFresh fresh h t) (x : ℝ) (u : ℕ) (old : Owner a b h t u) :
    let v := (grow g x parent fresh h t).ret
    ForestOwner a b h v.result parent (redirect a b v.events u) := by
  induction h generalizing n parent fresh u with
  | zero =>
    cases old with
    | leaf _ points =>
      by_cases same : x=t.2
      · simpa [grow,same,redirect,ForestOwner,Growth.elems] using (Or.inl (Owner.leaf t points) :
          Owner a b 0 t t.1 ∨ _)
      · by_cases lt : x<t.2
        · exact (by simp only [grow,same,ite_false,lt,ite_true,redirect,List.foldr_nil]; exact Or.inl ⟨t,List.mem_cons_of_mem _ List.mem_cons_self,Owner.leaf _ points⟩)
        · exact (by simp only [grow,same,lt,ite_false,redirect,List.foldr_nil]; exact Or.inl ⟨t,List.mem_cons_self,Owner.leaf _ points⟩)
  | succ h ih =>
    let c := (Directory.seek x t.2.dir []).ret.entry
    let z := (grow g x t.1 fresh h c.data).ret
    let up := (t.2.repair g (Directory.seek x t.2.dir []).ret (z.result.map (entry h))).ret
    let pre := redirect a b z.events u
    let o := attach t.1 parent z up
    have hc : c ∈ t.2.entries := focused h t x
    have cv := child_valid t wf c hc
    have ex := old.both
    have post := get_correct hg t wf parent fresh x
    change Cached.Correct g n (h+1) x (forget (h+1) t) (o.result.map (forget (h+1))) at post
    have seq := Store.repair_entries hg t.2 (count_fields t wf) x (z.result.map (entry h))
    change up.elems.flatMap Store.entries = _ at seq
    let pos := t.2.dir.page.position x
    have center : c = pos.val := (Directory.seek_spec x t.2.dir []).1.trans (t.2.dir.page.position_lookup x).symm
    have around := t.2.dir.page.position_eq x
    change pos.left++pos.val::pos.right = t.2.entries at around
    have oldOther (s : Child (Tree h)) (hs : s ∈ pos.left ∨ s ∈ pos.right) : s ∈ t.2.entries := by
      rw [←around]; exact hs.elim (List.mem_append_left _) (fun right => List.mem_append_right _ (List.mem_cons_of_mem _ right))
    have beforeUnique : (t.2.entries.flatMap (fun c => labels h c.data)).Nodup := (List.nodup_cons.mp uniq.1).2
    have noParent : t.1 ∉ t.2.entries.flatMap (fun c => labels h c.data) := (List.nodup_cons.mp uniq.1).1
    have untouched (s : Child (Tree h)) (hs : s ∈ pos.left ∨ s ∈ pos.right) : s ∈ up.elems.flatMap Store.entries := by
      rw [seq]; exact List.mem_append.mpr (hs.imp (List.mem_append_left _) (fun a => a))
    have splitChild (q : Tree h) (hq : q ∈ z.result.elems) : entry h q ∈ up.elems.flatMap Store.entries := by
      rw [seq]; apply List.mem_append_left; apply List.mem_append_right
      rw [Growth.elems_map]; exact List.mem_map_of_mem hq
    have fromNew (s : Child (Tree h)) (hs : s ∈ up.elems.flatMap Store.entries) :
        s ∈ pos.left ∨ s ∈ pos.right ∨ ∃ q ∈ z.result.elems, s=entry h q := by
      rw [seq] at hs
      rcases List.mem_append.mp hs with before|right
      · rcases List.mem_append.mp before with left|inside
        · exact Or.inl left
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (Growth.elems_map _ _ ▸ inside)
          exact Or.inr (Or.inr ⟨_,hq,rfl⟩)
      · exact Or.inr (Or.inl right)
    have earlier (q : Tree h) (hq : q ∈ z.result.elems) (both : Both a b h q) : Both a b h c.data :=
      ⟨(old_child_keys hg t wf x fresh a ex.1).mp (List.mem_flatMap.mpr ⟨q,hq,both.1⟩),
       (old_child_keys hg t wf x fresh b ex.2).mp (List.mem_flatMap.mpr ⟨q,hq,both.2⟩)⟩
    have cNoParent : t.1 ∉ labels h c.data := fun hit => noParent (List.mem_flatMap.mpr ⟨_,hc,hit⟩)
    have noParentEvents : t.1 ∉ z.events.map Event.old := fun hit => cNoParent (event_scope _ _ _ _ _ _ _ hit)
    have freshTop : t.1<fresh := uniq.2 _ List.mem_cons_self
    have fine (s : Child (Tree h)) (hs : s ∈ pos.left ∨ s ∈ pos.right) : s≠c := by
      have eq := congrArg (List.flatMap (fun c : Child (Tree h) => labels h c.data)) around
      have nonempty : id h c.data ∈ labels h c.data := by cases h <;> exact List.mem_cons_self
      intro same; subst s
      have split := eq ▸ beforeUnique
      simp only [List.flatMap_append,List.flatMap_cons] at split
      rw [←center] at split
      obtain ⟨_,sub,apart⟩ := List.nodup_append.mp split
      rcases hs with l|r
      · exact apart _ (List.mem_flatMap.mpr ⟨c,l,nonempty⟩) _ (List.mem_append_left _ nonempty) rfl
      · exact (List.nodup_append.mp sub).2.2 _ nonempty _ (List.mem_flatMap.mpr ⟨c,r,nonempty⟩) rfl
    have midway :
        (∃ s ∈ up.elems.flatMap Store.entries, Owner a b h s.data pre ∧ pre≠t.1) ∨
        (pre=t.1 ∧ ∀ s ∈ up.elems.flatMap Store.entries, ¬Both a b h s.data) := by
      cases old with
      | localNode _ _ none =>
        refine Or.inr ⟨redirect_other _ noParentEvents,?_⟩
        intro s hs has
        rcases fromNew s hs with l|r|⟨q,hq,rfl⟩
        · exact none _ (oldOther _ (Or.inl l)) has
        · exact none _ (oldOther _ (Or.inr r)) has
        · exact none _ hc (earlier _ hq (entry_data h q ▸ has))
      | child _ s hs placed =>
        by_cases sc : s=c
        · subst s
          have nested := ih c.data cv t.1 fresh (child_fresh t uniq c hc) u placed
          rcases nested with ⟨q,hq,place⟩|⟨here,separate⟩
          · have seen := place.address
            have belongs : pre ∈ forest h z.result := List.mem_flatMap.mpr ⟨q,hq,seen⟩
            have diff : pre≠t.1 := by
              intro eq; rw [eq] at belongs
              have pos := List.count_pos_iff.mpr belongs
              have counts := (identity hg c.data cv t.1 fresh x).2 t.1
              change (forest h z.result).count t.1 = _ at counts
              rw [counts,List.count_eq_zero.mpr cNoParent,ite_eq_right (fun hit => freshTop.not_ge hit.1)] at pos
              contradiction
            exact Or.inl ⟨_,splitChild q hq,by rw [entry_data]; exact place,diff⟩
          · refine Or.inr ⟨here,?_⟩
            intro d hd has
            have away (hside : d ∈ pos.left ∨ d ∈ pos.right) : False := by
              have first := shared_of_keys t wf a b ord d (oldOther d hside) has.1 has.2
              have second := shared_of_keys t wf a b ord c hc placed.both.1 placed.both.2
              exact fine d hside (Option.some.inj (first.symm.trans second))
            rcases fromNew d hd with l|r|⟨q,hq,rfl⟩
            · exact away (Or.inl l)
            · exact away (Or.inr r)
            · exact separate q hq (entry_data h q ▸ has)
        · have off : u ∉ z.events.map Event.old := fun hit =>
            distinct_siblings _ t.2.entries beforeUnique hs hc sc placed.address (event_scope _ _ _ _ _ _ _ hit)
          have preserved : pre=u := redirect_other _ off
          have leftOrRight : s ∈ pos.left ∨ s ∈ pos.right := by
            rw [←around] at hs
            rcases List.mem_append.mp hs with l|cr
            · exact Or.inl l
            · exact Or.inr ((List.mem_cons.mp cr).resolve_left (fun eq => sc (eq.trans center.symm)))
          exact Or.inl ⟨_,untouched _ leftOrRight,preserved ▸ placed,fun eq =>
            noParent (eq ▸ preserved ▸ List.mem_flatMap.mpr ⟨s,hs,placed.address⟩)⟩
    change ForestOwner a b (h+1) o.result parent (redirect a b o.events u)
    rcases midway with ⟨s,hs,home,diff⟩|⟨isTop,apart⟩
    · have top : redirect a b o.events u = pre := by
        cases e : up with
        | one => simp only [o,e,attach]; rfl
        | two l r => simp only [o,e,attach,redirect,List.foldr_cons]; change Event.apply _ a b pre = pre; simp [Event.apply,diff]
      rw [top]
      exact lift_child _ _ _ _ hs home
    · have localHome := split_local ord t ex x parent z up post apart
      have target : redirect a b o.events u = landing parent t.1 z a b up := by
        cases eq : up with
        | one a => simpa only [o,eq,attach,landing] using isTop
        | two l r =>
          simp only [o,eq,attach,redirect,List.foldr_cons]
          change Event.apply _ a b pre = _
          simp [Event.apply,isTop,landing]
      rw [target]
      exact localHome

end DCH.IntervalTree.BTree.Addressed
