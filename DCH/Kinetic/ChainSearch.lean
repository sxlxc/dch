module

public import DCH.Kinetic.ChainEdit

/-! A search for the first passing leaf of a monotone predicate. Testing a
child's cached last record determines whether that child contains a match. -/

@[expose] public section

namespace DCH.Kinetic.ChainTree

def MonotoneTest {α} (f : α → Bool) (xs : List α) :=
  xs.Pairwise (fun a b => f a = true → f b = true)

theorem branch_fails {α h} {t : Tree α h} {f : α → Bool} (mono : MonotoneTest f (items t))
    (fail : f (last t) = false) : (items t).find? f = none := by
  refine List.find?_eq_none.mpr (fun a ha pass => ?_)
  have final := (level α h).last_ok t
  change (items t).getLast? = some (last t) at final
  have eq := (List.getLast_eq_iff_getLast?_eq_some (List.ne_nil_of_mem ha)).mpr final
  have h := mono.rel_getLast_of_rel_getLast_getLast ha (fun x => x) pass
  rw [eq,fail] at h
  contradiction

theorem branch_passes {α h} {t : Tree α h} {f : α → Bool} (pass : f (last t) = true) :
    ((items t).find? f).isSome := by
  have mem := List.mem_of_mem_getLast? ((level α h).last_ok t)
  exact List.find?_isSome.mpr ⟨_,mem,pass⟩

theorem choose_find {α h} {f : α → Bool} (c : Children (Tree α h))
    (mono : MonotoneTest f (contents c.list)) :
    let s := choose (fun t => f (last t)) c
    MonotoneTest f (items s.child) ∧ (contents c.list).find? f = (items s.child).find? f := by
  cases c with
  | two a b =>
    change MonotoneTest f (items a ++ (items b ++ [])) at mono
    rw [List.append_nil] at mono
    obtain ⟨ma,mb,_⟩ := List.pairwise_append.mp mono
    change _ ∧ (items a ++ (items b ++ [])).find? f = _
    simp only [List.append_nil,List.find?_append]
    cases fa : f (last a) with
    | false => simpa [choose,fa,branch_fails ma fa] using (show MonotoneTest f (items b) from mb)
    | true =>
      obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp (branch_passes fa)
      simp [choose,fa,eq,MonotoneTest,ma]
  | three a b c =>
    change MonotoneTest f (items a ++ (items b ++ (items c ++ []))) at mono
    rw [List.append_nil] at mono
    obtain ⟨ma,mrest,_⟩ := List.pairwise_append.mp mono
    obtain ⟨mb,mc,_⟩ := List.pairwise_append.mp mrest
    change _ ∧ (items a ++ (items b ++ (items c ++ []))).find? f = _
    simp only [List.append_nil,List.find?_append]
    cases fa : f (last a) with
    | true =>
      obtain ⟨x,ea⟩ := Option.isSome_iff_exists.mp (branch_passes fa)
      simp [choose,fa,ea,MonotoneTest,ma]
    | false =>
      have ea := branch_fails ma fa
      cases fb : f (last b) with
      | true =>
        obtain ⟨x,eb⟩ := Option.isSome_iff_exists.mp (branch_passes fb)
        simp [choose,fa,fb,ea,eb,MonotoneTest,mb]
      | false =>
        simp [choose,fa,fb,ea,branch_fails mb fb,MonotoneTest,mc]

theorem search_ok {α} (f : α → Bool) : ∀ {h} (t : Tree α h), MonotoneTest f (items t) →
    ∀ a, (items t).find? f = some a → findLeaf f t = a := by
  intro h
  induction h with
  | zero =>
    intro t _ a hit
    change [t].find? f = some a at hit
    exact (List.mem_singleton.mp (List.mem_of_find?_eq_some hit)).symm
  | succ h ih =>
    intro t mono a hit
    obtain ⟨valid,pick⟩ := choose_find t.children mono
    exact ih _ valid a (pick.symm.trans hit)

def build {α} (xs : List α) : Option (Root α) × ℕ :=
  (finishRoots (h := 0) xs).val

theorem build_ok {α} (xs : List α) : sequence (build xs).1 = xs ∧ (build xs).2 ≤ 8*xs.length+1 := by
  obtain ⟨eq,cost⟩ := (finishRoots (h := 0) xs).property
  exact ⟨eq.trans (List.flatMap_singleton' xs),cost⟩

end DCH.Kinetic.ChainTree
