module

public import DCH.IntervalTree.NodeRecords
import Mathlib.Tactic

/-! The low-node population bound from actual canonical placements.
A chunk without any finite endpoint covers the entire real line. It can
belong only to the root, even when the root has no routing page. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Snapshot
open BTree Finset Set
open scoped Classical

def Root.name {g} : BTree.Root ℝ g → NodeName
  | .empty => (0,0)
  | .one x => (0,x)
  | .node (h := h) cs _ => (h+1,(cs.flatMap leaves).headD 0)

theorem Page.full {β ν : Type*} (p : Page ℝ β) (child : β → Route ν) (R : Range)
    (lo : R.lo = ⊥) (hi : R.hi = ⊤) (several : 1 < p.entries.length) :
    ((p.route child).layout.canonical R).ret = none := by
  cases p with
  | tip => simp [BTree.Page.entries] at several
  | fork k l r => simp [BTree.Page.route,Route.layout,Layout.canonical,lo,hi]

theorem root_unbounded {g} (hg : 2 ≤ g) (t : BTree.Root ℝ g) (R : Range) (lo : R.lo = ⊥) (hi : R.hi = ⊤) :
    ((t.layout hg).canonical R).ret = some (Root.name t) := by
  cases t with
  | empty | one => simp [BTree.Root.layout,Root.name,subtreeRoute,Route.layout,Layout.canonical]
  | node cs deg =>
    let ne := List.ne_nil_of_length_pos (by omega : 0 < cs.length)
    have full := Page.full (buildPage cs ne) (subtreeRoute hg) R lo hi (by rw [page_entries]; omega)
    simp [BTree.Root.layout,Layout.canonical,full,Root.name]

theorem finite_end {g} (hg : 2 ≤ g) (t : BTree.Root ℝ g) (c : Chunk) (u : NodeName)
    (home : ((t.layout hg).canonical c.range).ret = some u) (internal : u ≠ Root.name t)
    (wide : c.range.lo < c.range.hi) : ∃ x : ℝ, endsAt c x := by
  by_contra! absent
  have lf : c.range.lo = ⊥ := by
    by_contra ne
    have top : c.range.lo ≠ ⊤ := ne_top_of_lt wide
    exact absent _ (Or.inl (EReal.coe_toReal top ne).symm)
  have rf : c.range.hi = ⊤ := by
    by_contra ne
    have bot : c.range.hi ≠ ⊥ := ne_bot_of_gt wide
    exact absent _ (Or.inr (EReal.coe_toReal ne bot).symm)
  exact internal (Option.some.inj (home.symm.trans (root_unbounded hg t c.range lf rf)))

def assigned {g} (hg : 2 ≤ g) (t : BTree.Root ℝ g) (B : Finset Point) (h : ℕ) (u : NodeName) :=
  (blockChunks B h).filter (fun c => (t.layout hg |>.canonical c.range).ret == some u)

theorem low_home_size {g} (hg : 2 ≤ g) (t : BTree.Root ℝ g) (ord : t.keys.Pairwise (· < ·))
    (blocks : Finset (Finset Point)) (h : ℕ) (pos : 0 < h) (u : NodeName) (ownKeys : List ℝ)
    (rec : (u,ownKeys) ∈ t.records) (internal : u ≠ Root.name t)
    (historical : ∀ B ∈ blocks, ∀ c ∈ blockChunks B h, ∀ x, endsAt c x → x ∈ t.keys)
    (separate : PairSeparated (↑(blocks.biUnion id) : Set Point))
    (partition : (↑blocks : Set (Finset Point)).Pairwise Disjoint) :
    ∑ B ∈ blocks, ((assigned hg t B h u).map (fun c => c.lines.card)).sum ≤ 2*ownKeys.toFinset.card*(2*h) := by
  apply low_population blocks h pos ownKeys.toFinset _ (fun _ _ => List.filter_sublist) _ separate partition
  intro B hB c hc
  obtain ⟨mem,home⟩ := List.mem_filter.mp hc
  have realHome := beq_iff_eq.mp home
  obtain ⟨x,hx⟩ := finite_end hg t c u realHome internal (((blockChunks_valid B h pos).2 c mem).1)
  obtain ⟨keys,inTree,hk⟩ := t.home_key hg ord c.range x (ends_hit hx) (historical B hB c mem x hx) u realHome
  have eq := t.key_list_unique hg ord u keys ownKeys inTree rec
  exact ⟨x,List.mem_toFinset.mpr (eq ▸ hk),hx⟩

theorem addresses_installed {g} (hg : 2 ≤ g) (blocks : Finset (Finset Point)) (h : ℕ) (B : Finset Point)
    (hb : B ∈ blocks) (c : Chunk) (hc : c ∈ blockChunks B h) (x : ℝ) (e : endsAt c x) :
    x ∈ (tree hg blocks h).keys := by
  apply ((runKeys_correct hg _).2.2 x).mpr
  refine List.mem_flatMap.mpr ⟨B,Finset.mem_toList.mpr hb,List.mem_flatMap.mpr ⟨c,hc,?_⟩⟩
  rcases e with eq|eq <;> simp [eq,endpoint]

end DCH.IntervalTree.Snapshot
