module

public import DCH.IntervalTree.EndpointMaintenance
public import DCH.IntervalTree.SeedQueries
import Mathlib.Tactic

/-! The slot at every physical B-tree address covers its entire closed
subtree span. This includes spare lines whose placement is still valid
after a change of the canonical node. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Set Parametric Sentinels Cslib.Algorithms.Lean

def route : (h : ℕ) → Tree h → Route ℕ
  | 0,t => .child t.1 .stop
  | h+1,t => .child t.1 (t.2.dir.page.route (fun c => route h c.data)).layout

def Root.layout : Root → Layout ℕ
  | .empty => .stop
  | .live h t => (route h t).layout

theorem divides {g n h} (t : Tree (h+1)) (v : Valid g n (h+1) t) :
    t.2.dir.page.Divides Child.lo Child.hi :=
  (Directory.map_divides (forget h) t.2.dir).mp (Directory.fields v.1.fields).1

theorem extrema_match {g n h} (t : Tree (h+1)) (v : Valid g n (h+1) t) (c : Child (Tree h)) (hc : c ∈ t.2.entries) :
    (entry h c.data).lo=c.lo ∧ (entry h c.data).hi=c.hi := by
  have member : c.map (forget h) ∈ (forget (h+1) t).entries := by
    change _ ∈ (t.2.map _).entries; rw [Store.map_entries]; exact List.mem_map_of_mem hc
  have eq := (v.2 _ member).1.trans (forget_entry h c.data).symm
  exact ⟨(congrArg Child.lo eq).symm,(congrArg Child.hi eq).symm⟩

theorem route_ordered {g n h} (t : Tree h) (v : Valid g n h t) (S : Finset Point) (B : ℕ → Finset Point)
    (live : ∀ u, B u ⊆ S) (D : Set ℝ) (conn : D.OrdConnected) (within : ∀ x ∈ keys h t, x ∈ D) :
    ((route h t).layout.materialize B).Ordered S D := by
  induction h generalizing n D with
  | zero => exact ⟨live _,trivial⟩
  | succ h ih =>
    refine ⟨live _,?_⟩
    apply Page.route_ordered _ Child.lo Child.hi _ S B (divides t v) D conn
    · intro c hc; have ex := child_fields t v c hc; exact (ex.bound _ ex.first).2
    · intro c hc; have ex := child_fields t v c hc; rw [keys_succ] at within
      exact ⟨within _ (List.mem_flatMap.mpr ⟨c,hc,ex.first⟩),within _ (List.mem_flatMap.mpr ⟨c,hc,ex.last⟩)⟩
    · intro c hc E ec left right
      exact ih c.data (child_valid t v c hc) E ec (fun x hx => ec.out left right ((child_fields t v c hc).bound x hx))

theorem route_inside {g n h} (t : Tree h) (v : Valid g n h t) (within : ∀ x ∈ keys h t, x ∈ Icc (-1) 1) :
    Inside (route h t).layout := by
  induction h generalizing n with
  | zero => trivial
  | succ h ih =>
    apply pages_inside _ Child.lo Child.hi _ (divides t v)
    · intro c hc
      have ex := child_fields t v c hc; rw [keys_succ] at within
      exact ⟨(within _ (List.mem_flatMap.mpr ⟨c,hc,ex.last⟩)).1,(within _ (List.mem_flatMap.mpr ⟨c,hc,ex.first⟩)).2⟩
    · intro c hc; rw [keys_succ] at within
      exact ih c.data (child_valid t v c hc) (fun x hx => within _ (List.mem_flatMap.mpr ⟨c,hc,hx⟩))

private theorem page_slot {α ν : Type*} (p : Page ℝ α) (lo hi : α → ℝ) (r : α → Route ν) (sorted : p.Divides lo hi)
    (z : α) (mem : z ∈ p.entries) (D : Set ℝ) (ext : Icc (lo z) (hi z) ⊆ D) (u : ν) (I : Set ℝ)
    (_within : I ⊆ Icc (lo z) (hi z))
    (child : ∀ E : Set ℝ, Icc (lo z) (hi z) ⊆ E → ∃ F, (u,F) ∈ (r z).layout.slots E ∧ I ⊆ F) :
    ∃ F, (u,F) ∈ (p.route r).layout.slots D ∧ I ⊆ F := by
  induction p generalizing D with
  | tip a => obtain rfl := List.mem_singleton.mp mem; exact child D ext
  | fork k l t il ir =>
    rcases List.mem_append.mp mem with left|right
    · obtain ⟨F,slot,fit⟩ := il sorted.2.2.1 left (D ∩ Iio k) (fun x hx => ⟨ext hx,hx.2.trans_lt (sorted.1 _ left)⟩)
      exact ⟨F,List.mem_append_left _ slot,fit⟩
    · obtain ⟨F,slot,fit⟩ := ir sorted.2.2.2 right (D ∩ Ioi k) (fun x hx => ⟨ext hx,(sorted.2.1 _ right).trans_le hx.1⟩)
      exact ⟨F,List.mem_append_right _ slot,fit⟩

theorem site_slot {g n h} (t : Tree h) (v : Valid g n h t) (z : Site) (present : z ∈ sites h t) :
    z.span ⊆ (self h t).span ∧ ∀ D : Set ℝ, (self h t).span ⊆ D →
      ∃ E, (z.addr,E) ∈ (route h t).layout.slots D ∧ z.span ⊆ E := by
  induction h generalizing n with
  | zero =>
    obtain rfl := List.mem_singleton.mp present
    exact ⟨Subset.rfl,fun D fit => ⟨D,List.mem_cons_self,fit⟩⟩
  | succ h ih =>
    rcases List.mem_cons.mp present with rfl|below
    · exact ⟨Subset.rfl,fun D fit => ⟨D,List.mem_cons_self,fit⟩⟩
    · obtain ⟨c,hc,found⟩ := List.mem_flatMap.mp below
      obtain ⟨inner,slot⟩ := ih c.data (child_valid t v c hc) found
      have ex := child_fields t v c hc
      have parent := key_extrema t v
      have lc := parent.bound c.lo (keys_succ h t ▸ List.mem_flatMap.mpr ⟨c,hc,ex.first⟩)
      have rc := parent.bound c.hi (keys_succ h t ▸ List.mem_flatMap.mpr ⟨c,hc,ex.last⟩)
      have upper : Icc c.lo c.hi ⊆ (self (h+1) t).span := Icc_subset_Icc lc.1 rc.2
      have eq : (self h c.data).span=Icc c.lo c.hi := by simp [self,Site.span,(extrema_match t v c hc).1,(extrema_match t v c hc).2]
      rw [eq] at inner slot
      refine ⟨inner.trans upper,fun D fit => ?_⟩
      obtain ⟨F,found,within⟩ := page_slot t.2.dir.page Child.lo Child.hi (fun a => route h a.data) (divides t v) c hc D (upper.trans fit) z.addr z.span inner slot
      exact ⟨F,List.mem_cons_of_mem _ found,within⟩

theorem decoded_place {ν} (l : Layout ν) (inside : Inside l) (B : ν → Finset Point) (p : Point) (I : Set ℝ)
    (old : (l.materialize B).Placed p I) : ((decoded l).materialize B).Placed p (finite ⁻¹' I) := by
  induction l with
  | stop => contradiction
  | slot u l ih => exact old.imp_right (ih inside)
  | cut k l r il ir =>
    rcases old with ⟨fit,placed⟩|⟨fit,placed⟩
    · exact .inl ⟨fun x hx => (finite_lt inside.1 x).mp (fit hx),il inside.2.1 placed⟩
    · exact .inr ⟨fun x hx => (lt_finite inside.1 x).mp (fit hx),ir inside.2.2 placed⟩

theorem page_height {α β} (f : α → β) (d : Directory α) :
    (d.map f).page.height=d.page.height := by induction d <;> simp_all [Directory.map,Directory.page,Page.height]

theorem route_budget {g h n} (t : Tree h) (v : Valid g n h t) (B : ℕ → Finset Point) (K : ℕ) :
    ((route h t).layout.materialize B).queryBudget K ≤ (h+1)*levelCost g K+1 := by
  induction h generalizing n with
  | zero => change K+1+1 ≤ 1*levelCost g K+1; unfold levelCost; omega
  | succ h ih =>
    have b := Page.route_budget t.2.dir.page (fun c => route h c.data) B K _ (fun c hc => ih c.data (child_valid t v c hc))
    change K+1+_ ≤ ((h+1)+1)*levelCost g K+1
    rw [Nat.add_mul,Nat.one_mul]
    have height := v.1.shape
    change (t.2.dir.map (forget h)).page.height ≤ _ at height
    rw [page_height] at height; unfold levelCost at *; omega

end DCH.IntervalTree.BTree.Addressed
