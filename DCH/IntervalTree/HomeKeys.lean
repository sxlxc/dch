module

public import DCH.IntervalTree.BoundaryCount
import Mathlib.Tactic

/-! Finite endpoint witnesses for the local canonical owners computed
by routing. A projected endpoint at a separator cannot be a leaf key
of an ordered B-tree, since the cut is in a strict gap. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree

theorem Page.separates {g h} (p : Page ℝ (Tree ℝ g h)) (hg : 2 ≤ g)
    (ord : ∀ t ∈ p.entries, (leaves t).Pairwise (· < ·)) (split : p.Divides low high)
    {k : ℝ} {l r : Page ℝ (Tree ℝ g h)} (eq : p = .fork k l r) :
    (∀ x ∈ l.entries.flatMap leaves, x < k) ∧ (∀ x ∈ r.entries.flatMap leaves, k < x) := by
  subst p
  constructor
  · intro x hx; obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp hx
    exact (between_ends hg t (ord t (List.mem_append_left _ ht)) _ hx).2.trans_lt (split.1 t ht)
  · intro x hx; obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp hx
    exact (split.2.1 t ht).trans_le (between_ends hg t (ord t (List.mem_append_right _ ht)) _ hx).1

/-- Along the actual common path, carry a known finite endpoint into
the children selected by the two endpoint comparisons. -/
theorem Page.carry_endpoint {g h} (p : Page ℝ (Tree ℝ g h)) (hg : 2 ≤ g) (R : Range) (x : ℝ)
    (inRange : x ∈ R.points) (member : x ∈ p.entries.flatMap leaves)
    (ord : ∀ t ∈ p.entries, (leaves t).Pairwise (· < ·)) (split : p.Divides low high)
    (u : NodeName) (selected : ((p.route (subtreeRoute hg)).layout.canonical R).ret = some u) :
    ∃ c ∈ p.entries, x ∈ leaves c ∧ ((subtreeRoute hg c).layout.canonical R).ret = some u := by
  induction p with
  | tip t => exact ⟨t,List.mem_cons_self,by simpa [entries] using member,selected⟩
  | fork k l r il ir =>
    have classify := Page.separates (.fork k l r) hg ord split rfl
    have either : x ∈ l.entries.flatMap leaves ∨ x ∈ r.entries.flatMap leaves := by simpa [entries] using member
    by_cases left : R.hi < k
    · have less := EReal.coe_lt_coe_iff.mp (inRange.2.trans_lt left)
      have mem := either.resolve_right (fun hr => less.asymm (classify.2 x hr))
      obtain ⟨c,hc,hx,home⟩ := il mem (fun t ht => ord t (List.mem_append_left _ ht)) split.2.2.1
        (by simpa [route,Route.layout,Layout.canonical,left] using selected)
      exact ⟨c,List.mem_append_left _ hc,hx,home⟩
    · by_cases right : (k : EReal) < R.lo
      · have more := EReal.coe_lt_coe_iff.mp (right.trans_le inRange.1)
        have mem := either.resolve_left (fun hl => more.asymm (classify.1 x hl))
        obtain ⟨c,hc,hx,home⟩ := ir mem (fun t ht => ord t (List.mem_append_right _ ht)) split.2.2.2
          (by simpa [route,Route.layout,Layout.canonical,left,right] using selected)
        exact ⟨c,List.mem_append_right _ hc,hx,home⟩
      · simp [route,Route.layout,Layout.canonical,left,right] at selected

/-- Ghost leaf sets of all uniquely named physical subtrees. -/
def records {g} : {h : ℕ} → Tree ℝ g h → List (NodeName × List ℝ)
  | 0,x => [((0,x),[x])]
  | h+1,t => ((h+1,low t),leaves t)::t.val.flatMap records

def Root.records {g} : Root ℝ g → List (NodeName × List ℝ)
  | .empty => [((0,0),[])]
  | .one x => [((0,x),[x])]
  | .node (h := h) cs _ => ((h+1,(cs.flatMap leaves).headD 0),cs.flatMap leaves)::cs.flatMap BTree.records

theorem subtree_home_key {g h} (hg : 2 ≤ g) (t : Tree ℝ g h) (ord : (leaves t).Pairwise (· < ·))
    (R : Range) (x : ℝ) (within : x ∈ R.points) (member : x ∈ leaves t) (u : NodeName)
    (home : ((subtreeRoute hg t).layout.canonical R).ret = some u) :
    ∃ ks, (u,ks) ∈ records t ∧ x ∈ ks := by
  induction h with
  | zero =>
    obtain rfl : ((0,t) : NodeName) = u := by simpa [subtreeRoute,Route.layout,Layout.canonical] using home
    exact ⟨[t],List.mem_cons_self,member⟩
  | succ h ih =>
    let ne : t.val ≠ [] := List.ne_nil_of_length_pos (by have := t.property.1; omega)
    let p := buildPage t.val ne
    by_cases own : u = (h+1,low t)
    · exact ⟨leaves t,own ▸ List.mem_cons_self,member⟩
    · have desc : ((p.route (subtreeRoute hg)).layout.canonical R).ret = some u := by
        change ((Layout.slot (h+1,low t) ((p.route (subtreeRoute hg)).layout)).canonical R).ret = some u at home
        cases val : ((p.route (subtreeRoute hg)).layout.canonical R).ret with
        | none => simp [Layout.canonical,val,Ne.symm own] at home
        | some v => simpa [Layout.canonical,val] using home
      have entries : p.entries = t.val := page_entries _ _
      obtain ⟨c,hc,hx,sel⟩ := Page.carry_endpoint p hg R x within (by rw [entries]; exact member)
        (by rw [entries]; exact (List.pairwise_flatMap.mp ord).1) (page_divides hg _ ne ord) u desc
      rw [entries] at hc
      obtain ⟨ks,rec,contains⟩ := ih c ((List.pairwise_flatMap.mp ord).1 c hc) hx sel
      exact ⟨ks,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,rec⟩),contains⟩

end DCH.IntervalTree.BTree
