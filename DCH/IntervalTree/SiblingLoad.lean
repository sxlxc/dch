module

public import DCH.IntervalTree.TransientLoad
import Mathlib.Tactic

/-! Newly allocated sibling addresses receive handles from exactly one
split in an insertion cascade. This bounds the transient sizes seen by
secondary insertions, independently of the full-set history length. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Set

theorem siblings {g n h} (_hg : 2≤g) (t : Tree h) (v : Valid g n h t) (p f : ℕ) (x : ℝ) :
    let z := (grow g x p f h t).ret
    (z.events.map Event.sibling).Nodup ∧ ∀ e ∈ z.events, e.sibling<z.fresh := by
  induction h generalizing n p f with
  | zero =>
    by_cases eq : x=t.2 <;> by_cases lt : x<t.2 <;> simp [grow,eq,lt]
  | succ h ih =>
    let c := (Directory.seek x t.2.dir []).ret.entry
    let z := (grow g x t.1 f h c.data).ret
    let ps := (t.2.repair g (Directory.seek x t.2.dir []).ret (z.result.map (entry h))).ret
    obtain ⟨unique,scope⟩ := ih c.data (child_valid t v c (focused h t x)) t.1 f
    change (z.events.map Event.sibling).Nodup at unique
    change ∀ e ∈ z.events, e.sibling<z.fresh at scope
    change ((attach t.1 p z ps).events.map Event.sibling).Nodup ∧ ∀ e ∈ (attach t.1 p z ps).events, e.sibling<(attach t.1 p z ps).fresh
    cases ps with
    | one => exact ⟨unique,scope⟩
    | two l r =>
      refine ⟨List.nodup_cons.mpr ⟨?_,unique⟩,?_⟩
      · rintro mem; obtain ⟨e,he,eq⟩ := List.mem_map.mp mem; exact (scope e he).ne eq
      · intro e mem; rcases List.mem_cons.mp mem with rfl|sub
        · exact Nat.lt_succ_self _
        · exact (scope e sub).trans (Nat.lt_succ_self _)

theorem add_siblings {g} (hg : 2≤g) (s : State) (v : s.Valid g) (x : ℝ) :
    ((add g x s).ret.2.map Event.sibling).Nodup := by
  cases s with | mk root f =>
    cases root with
    | empty => exact List.nodup_nil
    | live h t => exact (siblings hg t v.1 f (f+1) x).1

theorem root_sites_labels (t : Root) : t.sites.map Site.addr=t.labels := by cases t <;> simp [Root.sites,Root.labels,sites_labels]

theorem Root.owns_label {t : Root} {a b u} (h : t.Owns a b u) : u ∈ t.labels := by
  cases t with
  | empty => contradiction
  | live => exact Owner.address h

theorem redirect_append (a b : ℝ) (xs ys : List Event) (k : ℕ) :
    redirect a b (xs++ys) k=redirect a b xs (redirect a b ys k) := by simp [redirect,List.foldr_append]

end DCH.IntervalTree.BTree.Addressed

namespace DCH.IntervalTree.Maintenance
open BTree Parametric Finset
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

theorem partial_size {g h} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H)
    (tree : s.endpoints.Valid g) (bounded : ∀ y ∈ s.endpoints.root.forget.keys, y ∈ Set.Icc (-1) 1)
    (homes : s.Canonical) (valid : BucketMemory.Valid hp point s.db) (inj : s.Inj point)
    (bs : Finset (Finset Point)) (parts : ∀ B,Maintained.Partition B h) (origin : s.Origin point bs parts)
    (x : ℝ) (es : List Addressed.Event) (portion : es.Sublist (Addressed.add g x s.endpoints).ret.2) (u : ℕ) :
    let t := (BucketMemory.splits hp point s.bounds s.db es).ret
    t.links.canonical.count u ≤ bs.card*(2*(2*g)*(2*h))+bs.card*(2*(2*h)) := by
  let all := (Addressed.add g x s.endpoints).ret.2
  have oldCap (k) := canonical_size hg s tree bounded homes valid.1 point inj bs parts origin k
  have known (xs : List Addressed.Event) (portion : xs.Sublist all) (k : ℕ) (prior : k<s.endpoints.fresh+1) :=
    (existing_load hg hp point s tree valid inj bs parts origin x xs portion k prior).trans (Nat.add_le_add_right (oldCap k) _)
  by_cases old : u<s.endpoints.fresh+1
  · exact known es portion u old
  let t := (BucketMemory.splits hp point s.bounds s.db es).ret
  have ⟨vt,canon,_⟩ := BucketMemory.splits_ok hp point s.bounds s.db valid es
  obtain ⟨_,book⟩ := vt.1.2.1
  have pop := Registry.occupants_ok book u
  have shape := Addressed.add_shape hg s.endpoints tree x
  have src (e : Addressed.Event) (he : e ∈ es) : e.old<s.endpoints.fresh := by
    obtain ⟨z,hz,equal,_⟩ := shape.source e (portion.mem he)
    exact tree.2.2 _ (Addressed.root_sites_labels _ ▸ equal ▸ List.mem_map_of_mem hz)
  have parent (e : Addressed.Event) (he : e ∈ es) : e.parent≠u := by
    rcases shape.parents e (portion.mem he) with eq|⟨z,hz,eq⟩
    · omega
    · have low := tree.2.2 e.parent (Addressed.root_sites_labels _ ▸ eq ▸ List.mem_map_of_mem hz); omega
  have noOld {i v} (mem : s.db.links.canonical.owner i=some v) : v≠u := by
    have l := tree.2.2 _ (Addressed.Root.owns_label (homes _ _ mem).2); omega
  have backward {xs : List Addressed.Event} (part : xs.Sublist es) (no : u ∉ xs.map Addressed.Event.sibling)
      {a b k} (endAt : Addressed.redirect a b xs k=u) : k=u := by
    rcases Addressed.incoming xs no endAt with eq|⟨e,he,hit,_⟩
    · exact eq
    · exact (parent e (part.mem he) hit).elim
  by_cases new : u ∈ es.map Addressed.Event.sibling
  · obtain ⟨e,he,sibling⟩ := List.mem_map.mp new
    obtain ⟨above,below,seq⟩ := List.append_of_mem he
    have nd := (Addressed.add_siblings hg s.endpoints tree x).sublist (portion.map _)
    rw [seq,List.map_append,List.map_cons] at nd
    obtain ⟨_,tail,apart⟩ := List.nodup_append.mp nd
    have up : above.Sublist es := seq ▸ List.sublist_append_left ..
    have low : below.Sublist es := seq ▸ (List.sublist_cons_self ..).trans (List.sublist_append_right ..)
    have absentUp : u ∉ above.map Addressed.Event.sibling := fun hm => apart _ hm _ List.mem_cons_self sibling.symm
    have absentLow : u ∉ below.map Addressed.Event.sibling := sibling ▸ (List.nodup_cons.mp tail).1
    let oldPart := (BucketMemory.splits hp point s.bounds s.db below).ret
    obtain ⟨prior,thenHome,_⟩ := BucketMemory.splits_ok hp point s.bounds s.db valid below
    obtain ⟨_,b⟩ := prior.1.2.1
    have occ := Registry.occupants_ok b e.old
    have incl : Registry.occupants t.links.canonical u ⊆ Registry.occupants oldPart.links.canonical e.old := by
      intro i hi
      have toU := (pop.2 i).mp hi; rw [canon] at toU
      apply (occ.2 i).mpr; rw [thenHome]
      cases start : s.db.links.canonical.owner i with
      | none => simp [BucketMemory.finalHome,start] at toU
      | some k =>
        have dest : Addressed.redirect (s.bounds i).1 (s.bounds i).2 (above++e::below) k=u := by simpa [seq,BucketMemory.finalHome,start] using toU
        rw [Addressed.redirect_append] at dest
        have beforeStep :=  backward up absentUp dest
        let before := Addressed.redirect (s.bounds i).1 (s.bounds i).2 below k
        change e.apply _ _ before=u at beforeStep
        have hit : before=e.old := by
          by_contra ne; rw [Addressed.Event.apply,ite_eq_right ne] at beforeStep
          exact noOld start (backward low absentLow beforeStep)
        simp [BucketMemory.finalHome,start,show Addressed.redirect _ _ below k=e.old from hit]
    exact (pop.1 ▸ occ.1 ▸ card_le_card incl).trans (known below (low.trans portion) e.old ((src e he).trans (Nat.lt_succ_self _)))
  · have empty : Registry.occupants t.links.canonical u=∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      have toU := (pop.2 i).mp hi; rw [canon] at toU
      cases start : s.db.links.canonical.owner i with
      | none => simp [BucketMemory.finalHome,start] at toU
      | some k =>
        have dest : Addressed.redirect (s.bounds i).1 (s.bounds i).2 es k=u := by simpa [BucketMemory.finalHome,start] using toU
        exact noOld start (backward (List.Sublist.refl _) new dest)
    change t.links.canonical.count u ≤ _; rw [←pop.1,show Registry.occupants _ u=_ from empty]; exact Nat.zero_le _

end DCH.IntervalTree.Maintenance
