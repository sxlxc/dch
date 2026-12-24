module

public import DCH.Hull.ChartBucketSeekHit
import Mathlib.Tactic

/-! A local replacement preserves the exact symbolic names stored in
a page, including the extrema rebuilt by every pairing round. This
also handles either half of an overflowing child list. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Well
open IntervalTree Sentinels.Symbolic
open scoped Classical
variable {k : ℕ} {ok cond : Sentinels.Symbolic.Tree k→Prop} {p : Page (Sentinels.Symbolic.Tree k)}
    {x y : Sentinels.Symbolic.Tree k}

theorem weaken (valid : Well k ok p) (imp : ∀t,ok t → cond t) : Well k cond p := by
  induction valid with
  | tip v => exact .tip (imp _ v)
  | link _ _ l r => exact .link l r

theorem pairs {xs : List (Page (Sentinels.Symbolic.Tree k))} (valid : ∀p∈xs,Well k ok p) :
    ∀p∈(Page.pairs xs).ret,Well k ok p := by
  induction xs using Page.pairs.induct with
  | case1 | case2 => exact valid
  | case3 a b xs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|mem
    · exact .link (valid _ List.mem_cons_self) (valid _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact ih (fun _ hx => valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) _ mem

theorem collapse (v : Well k ok p) {xs : List (Page (Sentinels.Symbolic.Tree k))}
    (valid : ∀p∈xs,Well k ok p) : Well k ok (Page.collapse p xs).ret := by
  induction xs using Page.collapse.induct p with
  | case1 => rw [Page.collapse];exact v
  | case2 => rw [Page.collapse];exact valid _ List.mem_cons_self
  | case3 a b xs pass ih => rw [Page.collapse];exact ih (pairs valid)

theorem collect (valid : Well k ok p) (xs : List (Item (Sentinels.Symbolic.Tree k)))
    (acc : ∀i∈xs,Well k ok (.tip i)) :
    ∀i∈(Page.collect p xs).ret,Well k ok (.tip i) := by
  induction valid generalizing xs with
  | tip v =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · exact .tip v
    · exact acc _ mem
  | link _ _ l r => exact l _ (r xs acc)

theorem packed (start : ok x) (valid : Well k ok p) (n : ℕ) :
    Well k ok (Store.pack (entry k x) (Page.collect p []).ret n).ret.dir := by
  apply collapse (Well.tip start)
  intro q hq
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  exact valid.collect [] (by simp) e he

theorem closed (valid : Well k ok p) (exp : Point→ℕ) (key : Leaf)
    (frames : List (Page.Frame (Sentinels.Symbolic.Tree k)))
    (outer : ∀q,Well k ok q → Well k ok (Page.close frames q).ret)
    {q} (replacement : Well k ok q) :
    Well k ok (Page.close (p.seek exp (.key key.atom) frames).ret.1.path q).ret := by
  induction valid generalizing frames with
  | tip => exact outer q replacement
  | @link l r left right il ir =>
    simp only [Page.link,Page.seek]
    split
    · exact il (.left r::frames) (fun _ v => outer _ (.link v right))
    · exact ir (.right l::frames) (fun _ v => outer _ (.link left v))

theorem fit {s : Store (Sentinels.Symbolic.Tree k)}
    (valid : Well k ok s.dir) (exp : Point→ℕ) (key : Leaf)
    (l : ok x) (r : ok y) {g : ℕ} (room : s.arity<2*g) {out}
    (eq : (s.repair g (s.dir.seek exp (.key key.atom) []).ret.1
      (.two (entry k x) (entry k y))).ret=.one out) :
    Well k ok out.dir := by
  simp only [Store.repair,room,↓reduceIte,BTree.Growth.one.injEq] at eq
  subst out
  exact packed l (valid.closed exp key [] (fun _ proof => proof) (.link (.tip l) (.tip r))) _
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Well
