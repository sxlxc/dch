module

public import DCH.IntervalTree.RootSplits
import Mathlib.Tactic

/-! Canonical population at each internal node of the concrete B-tree,
including nodes reached through a binary routing page of an ancestor. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree

def Page.project {β : Type*} (I : Range) : Page ℝ β → Option β
  | .tip b => some b
  | .fork k l r => if I.hi < k then l.project I else if (k : EReal) < I.lo then r.project I else none

theorem Page.project_mem {β : Type*} (p : Page ℝ β) (I : Range) {b : β} (eq : p.project I = some b) : b ∈ p.entries := by
  induction p with
  | tip => simpa [project,entries] using (Option.some.inj eq).symm
  | fork k l r il ir =>
    unfold project at eq
    split at eq
    · exact List.mem_append_left _ (il eq)
    · split at eq
      · exact List.mem_append_right _ (ir eq)
      · contradiction

theorem Page.project_canonical {β ν : Type*} (p : Page ℝ β) (I : Range) (child : β → Route ν) :
    ((p.route child).layout.canonical I).ret =
      (p.project I).bind (fun t => ((child t).layout.canonical I).ret) := by
  induction p with
  | tip => rfl
  | fork k l r il ir =>
    by_cases left : I.hi < k
    · simp [route,Route.layout,Layout.canonical,project,left,il]
    · by_cases right : (k : EReal) < I.lo <;> simp [route,Route.layout,Layout.canonical,project,left,right,ir]

/-- The separator set belongs to the one page at this address and is
independent of the particular chunk. -/
def pages {g} (hg : 2 ≤ g) : {h : ℕ} → Tree ℝ g h → List (NodeName × Finset ℝ)
  | 0,_ => []
  | h+1,t =>
    let p := buildPage t.val (List.ne_nil_of_length_pos (by have := t.property.1; omega))
    ((h+1,low t),(p.route (subtreeRoute hg)).keys)::t.val.flatMap (pages hg)

theorem page_keys_bound {g} (hg : 2 ≤ g) {h} (cs : List (Tree ℝ g h)) (ne : cs ≠ [])
    (arity : cs.length ≤ 2*g) :
    ((buildPage cs ne).route (subtreeRoute hg)).keys.card < 2*g := by
  have sub {β ν : Type} (p : Page ℝ β) (f : β → Route ν) (empty : ∀ b ∈ p.entries, (f b).keys = ∅) :
      (p.route f).keys.card < p.entries.length := by
    induction p with
    | tip b => simp [Page.route,Page.entries,empty b (by simp [Page.entries])]
    | fork k l r il ir =>
      have hl := il (fun z hz => empty z (List.mem_append_left _ hz))
      have hr := ir (fun z hz => empty z (List.mem_append_right _ hz))
      have cap := Finset.card_union_le (l.route f).keys (r.route f).keys
      have add := Finset.card_insert_le k ((l.route f).keys ∪ (r.route f).keys)
      simp only [Page.route,Route.keys,Page.entries,List.length_append]; omega
  have bound := sub (buildPage cs ne) (subtreeRoute hg) (by
    intro c _
    cases h with
    | zero => rfl
    | succ => rfl)
  rw [page_entries] at bound
  exact bound.trans_le arity

theorem subtree_home_page {g} (hg : 2 ≤ g) {h} (t : Tree ℝ g h) (I : Range) (u : NodeName)
    (elevated : 0 < u.1) (selected : ((subtreeRoute hg t).layout.canonical I).ret = some u) :
    ∃ cuts, (u,cuts) ∈ pages hg t ∧ ∃ x ∈ cuts, x ∈ I.points := by
  induction h with
  | zero =>
    have eq : ((0,t) : NodeName) = u := by simpa [subtreeRoute,Route.layout,Layout.canonical] using selected
    subst u; exact (Nat.lt_irrefl 0 elevated).elim
  | succ h ih =>
    let addr := (h+1,low t)
    let ne : t.val ≠ [] := List.ne_nil_of_length_pos (by have := t.property.1; omega)
    let p := buildPage t.val ne
    let r := p.route (subtreeRoute hg)
    change ((Layout.slot addr r.layout).canonical I).ret = some u at selected
    by_cases self : u = addr
    · subst u
      exact ⟨r.keys,List.mem_cons_self,page_home_crosses hg _ ne addr rfl _ selected⟩
    · have child : (r.layout.canonical I).ret = some u := by
        cases val : (r.layout.canonical I).ret with
        | none => simp [Layout.canonical,val,Ne.symm self] at selected
        | some v => simpa [Layout.canonical,val] using selected
      change ((p.route (subtreeRoute hg)).layout.canonical I).ret = some u at child
      rw [Page.project_canonical] at child
      obtain ⟨c,hit,sel⟩ := Option.bind_eq_some_iff.mp child
      have member := p.project_mem I hit
      change c ∈ (buildPage _ _).entries at member
      rw [page_entries] at member
      obtain ⟨keys,rec,meet⟩ := ih c sel
      exact ⟨keys,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,member,rec⟩),meet⟩

def localPages {g} (hg : 2 ≤ g) : Root ℝ g → List (NodeName × Finset ℝ)
  | .empty | .one _ => []
  | .node (h := h) cs deg =>
    let p := buildPage cs (List.ne_nil_of_length_pos (by omega))
    ((h+1,(cs.flatMap leaves).headD 0),(p.route (subtreeRoute hg)).keys)::cs.flatMap (pages hg)

theorem page_owner {g h} (hg : 2 ≤ g) (t : Tree ℝ g h) (e : NodeName × Finset ℝ)
    (member : e ∈ pages hg t) : e.1.1 ≤ h ∧ e.1.2 ∈ leaves t ∧ e.2.card < 2*g := by
  induction h with
  | zero => contradiction
  | succ h ih =>
    rcases List.mem_cons.mp member with rfl|hm
    · exact ⟨le_rfl,(ends_mem hg t).1,page_keys_bound hg _ _ t.property.2⟩
    · obtain ⟨c,hc,rec⟩ := List.mem_flatMap.mp hm
      obtain ⟨height,low,card⟩ := ih c rec
      exact ⟨height.trans (Nat.le_succ _),List.mem_flatMap.mpr ⟨c,hc,low⟩,card⟩

theorem page_records {g h} (hg : 2 ≤ g) (t : Tree ℝ g h) :
    ((pages hg t).map Prod.fst).Sublist ((records t).map Prod.fst) := by
  induction h with
  | zero => exact List.nil_sublist _
  | succ h ih =>
    simp only [pages,records,List.map_cons,List.map_flatMap]
    exact List.Sublist.cons_cons _ (List.Sublist.flatMap_right _ (fun c _ => ih c))

theorem Root.pages_unique {g} (hg : 2 ≤ g) (t : Root ℝ g) (ord : t.keys.Pairwise (· < ·)) :
    ((localPages hg t).map Prod.fst).Nodup := by
  have allNames : (t.records.map Prod.fst).Nodup := List.pairwise_map.mpr (t.records_unique hg ord)
  apply List.Nodup.sublist _ allNames
  cases t with
  | empty | one => exact List.nil_sublist _
  | node cs deg =>
    simp only [localPages,Root.records,List.map_cons,List.map_flatMap]
    exact List.Sublist.cons_cons _ (List.Sublist.flatMap_right _ (fun c _ => page_records hg c))

theorem Root.home_page {g} (hg : 2 ≤ g) (t : Root ℝ g) (I : Range) (u : NodeName)
    (elevated : 0 < u.1) (selected : ((t.layout hg).canonical I).ret = some u) :
    ∃ cuts, (u,cuts) ∈ localPages hg t ∧ ∃ x ∈ cuts, x ∈ I.points := by
  cases t with
  | empty | one =>
    simp [Root.layout,subtreeRoute,Route.layout,Layout.canonical] at selected
    subst u; exact (Nat.lt_irrefl 0 elevated).elim
  | node cs deg =>
    rename_i h
    let addr : NodeName := (h+1,(cs.flatMap leaves).headD 0)
    let ne := List.ne_nil_of_length_pos (by omega : 0 < cs.length)
    let p := buildPage cs ne
    let r := p.route (subtreeRoute hg)
    change ((Layout.slot addr r.layout).canonical I).ret = some u at selected
    by_cases self : u = addr
    · subst u; exact ⟨r.keys,List.mem_cons_self,page_home_crosses hg _ ne addr rfl _ selected⟩
    · have sub : (r.layout.canonical I).ret = some u := by
        cases val : (r.layout.canonical I).ret with
        | none => simp [Layout.canonical,val,Ne.symm self] at selected
        | some v => simpa [Layout.canonical,val] using selected
      change ((p.route (subtreeRoute hg)).layout.canonical I).ret = some u at sub
      rw [Page.project_canonical] at sub
      obtain ⟨c,hit,sel⟩ := Option.bind_eq_some_iff.mp sub
      have member := p.project_mem I hit
      change c ∈ (buildPage _ _).entries at member
      rw [page_entries] at member
      obtain ⟨keys,rec,meet⟩ := subtree_home_page hg c I u elevated sel
      exact ⟨keys,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,member,rec⟩),meet⟩

end DCH.IntervalTree.BTree
