module

public import DCH.Unified.JoinDelete.Ops
public import DCH.JoinDelete.CheckedSpace
import Mathlib.Tactic

/-! Tagged abstract Join–Delete tree model (`TNode M`) keyed by `(intBaseAddr, Point)`.
Handles re-inserted points that were previously hidden tombstones in another joined block,
reuses all convex-geometry theorems from `DCH.JoinDelete`, and supplies all amortized
credit inequalities and inductive linear peak-space bounds. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.JoinDelete
open PointerMachine HeapFrame Merger Finset
open DCH.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-- A physical element stored in a leaf: its unique block-owned internal base address
paired with its geometric point. -/
abbrev Elem := ℕ × Point

/-- Tagged Join–Delete tree parameterized directly over a concrete `M : PhysMerger`. -/
inductive TNode (M : PhysMerger) where
  | leaf (xs : List Elem)
  | fork (left right : TNode M) (dir : ℕ) (loc : LocatorTable) (phiM : ℕ) (ownM : Rows 10)

namespace TNode
variable {M : PhysMerger}

def elems : TNode M → Finset Elem
  | .leaf xs => xs.toFinset
  | .fork l r _ _ _ _ => l.elems ∪ r.elems

def pts (t : TNode M) : Finset Point := t.elems.image Prod.snd

def addrs (t : TNode M) : Finset ℕ := t.elems.image Prod.fst

def liveElems (live : ℕ → Bool) (t : TNode M) : Finset Elem :=
  t.elems.filter (fun e => live e.1 = true)

def livePts (live : ℕ → Bool) (t : TNode M) : Finset Point :=
  (t.liveElems live).image Prod.snd

def proper : TNode M → Bool
  | .leaf _ => false
  | .fork .. => true

def nodes : TNode M → ℕ
  | .leaf _ => 1
  | .fork l r _ _ _ _ => l.nodes + r.nodes + 1

def entries : TNode M → ℕ
  | .leaf xs => xs.length
  | .fork l r _ _ _ _ => l.entries + r.entries + (vertexFinset (l.pts ∪ r.pts)).card

def mergerPhi : TNode M → ℕ
  | .leaf _ => 0
  | .fork l r _ _ phiM _ => l.mergerPhi + r.mergerPhi + phiM

def mergerSpace : TNode M → ℕ
  | .leaf _ => 0
  | .fork l r _ _ _ ownM => l.mergerSpace + r.mergerSpace + ownM.keys.card

/-- Unique internal base address of a visible point `q` in `t` (arbitrary if absent). -/
def handleOf (t : TNode M) (q : Point) : ℕ :=
  if h : ∃ b, (b, q) ∈ t.elems then Classical.choose h else 0

/-- Internal directory mapping each input point of a fork merger to its unique `intBase` address. -/
def forkDir (l r : TNode M) : Directory :=
  ⟨fun q => if q ∈ vertexFinset l.pts then l.handleOf q else r.handleOf q,
    fun _ => 0, fun _ => none⟩

/-- Fork-orientation helper matching `DCH.JoinDelete.forkAt`. -/
def forkAt (d : Bool) (c sib : TNode M) (dir : ℕ) (loc : LocatorTable) (phiM : ℕ) (ownM : Rows 10) :
    TNode M :=
  if d then .fork sib c dir loc phiM ownM else .fork c sib dir loc phiM ownM

@[simp] theorem pts_leaf (xs : List Elem) : (TNode.leaf (M := M) xs).pts = (xs.map Prod.snd).toFinset := by
  ext q; simp [pts, elems]

@[simp] theorem pts_fork (l r : TNode M) (dir loc phiM ownM) :
    (TNode.fork l r dir loc phiM ownM).pts = l.pts ∪ r.pts := by
  simp [pts, elems, image_union]

@[simp] theorem addrs_fork (l r : TNode M) (dir loc phiM ownM) :
    (TNode.fork l r dir loc phiM ownM).addrs = l.addrs ∪ r.addrs := by
  simp [addrs, elems, image_union]

@[simp] theorem forkAt_elems (d : Bool) (c sib : TNode M) (dir loc phiM ownM) :
    (forkAt d c sib dir loc phiM ownM).elems = c.elems ∪ sib.elems := by
  cases d <;> simp [forkAt, elems, union_comm]

@[simp] theorem forkAt_pts (d : Bool) (c sib : TNode M) (dir loc phiM ownM) :
    (forkAt d c sib dir loc phiM ownM).pts = c.pts ∪ sib.pts := by
  cases d <;> simp [forkAt, pts_fork, union_comm]

@[simp] theorem forkAt_addrs (d : Bool) (c sib : TNode M) (dir loc phiM ownM) :
    (forkAt d c sib dir loc phiM ownM).addrs = c.addrs ∪ sib.addrs := by
  cases d <;> simp [forkAt, addrs_fork, union_comm]

@[simp] theorem forkAt_mergerPhi (d : Bool) (c sib : TNode M) (dir loc phiM ownM) :
    (forkAt d c sib dir loc phiM ownM).mergerPhi = c.mergerPhi + sib.mergerPhi + phiM := by
  cases d <;> simp [forkAt, mergerPhi, add_comm]

/-- Structural validity of a tagged Join–Delete tree:
every leaf stores a strictly x-increasing upper chain with distinct addresses,
every fork has address-disjoint children with disjoint visible hulls, and its
merger represents `inputsAt false l.pts r.pts` under `forkDir l r`. -/
def Valid (M : PhysMerger) : TNode M → Prop
  | .leaf xs =>
      xs.map Prod.snd = UpperChain (xs.map Prod.snd).toFinset ∧
      (xs.map Prod.fst).Nodup
  | .fork l r dir loc phiM ownM =>
      l.Valid M ∧ r.Valid M ∧
      Disjoint l.addrs r.addrs ∧
      Disjoint (vertexFinset l.pts) (vertexFinset r.pts) ∧
      M.Rep (forkDir l r) dir (inputsAt false l.pts r.pts) loc phiM ownM

theorem Valid.disjoint_elems {l r : TNode M} (h : Disjoint l.addrs r.addrs) :
    Disjoint l.elems r.elems := by
  rw [Finset.disjoint_left] at h ⊢
  intro e hel her
  exact h (mem_image_of_mem Prod.fst hel) (mem_image_of_mem Prod.fst her)

theorem Valid.addr_unique {t : TNode M} (hv : t.Valid M) :
    ∀ {e1 e2 : Elem}, e1 ∈ t.elems → e2 ∈ t.elems → e1.1 = e2.1 → e1 = e2 := by
  induction t with
  | leaf xs =>
    obtain ⟨_, hnd⟩ := hv
    intro e1 e2 h1 h2 eq
    have hm1 := List.mem_toFinset.mp h1
    have hm2 := List.mem_toFinset.mp h2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm2
    have hij : i = j := by
      have := List.nodup_iff_injective_getElem.mp hnd
      have hget : (xs.map Prod.fst)[i]'(by simpa using hi) = (xs.map Prod.fst)[j]'(by simpa using hj) := by
        simpa using eq
      have hfin := this (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) hget
      simpa using hfin
    subst hij; rfl
  | fork l r _ _ _ _ il ir =>
    obtain ⟨hl, hr, hdisA, _, _⟩ := hv
    intro e1 e2 h1 h2 eq
    rcases mem_union.mp h1 with h1l | h1r <;> rcases mem_union.mp h2 with h2l | h2r
    · exact il hl h1l h2l eq
    · exfalso
      have hm1 : e1.1 ∈ l.addrs := mem_image_of_mem Prod.fst h1l
      have hm2 : e1.1 ∈ r.addrs := eq ▸ mem_image_of_mem Prod.fst h2r
      exact Finset.disjoint_left.mp hdisA hm1 hm2
    · exfalso
      have hm1 : e1.1 ∈ r.addrs := mem_image_of_mem Prod.fst h1r
      have hm2 : e1.1 ∈ l.addrs := eq ▸ mem_image_of_mem Prod.fst h2l
      exact Finset.disjoint_left.mp hdisA hm2 hm1
    · exact ir hr h1r h2r eq

/-- Every visible vertex `q ∈ vertexFinset t.pts` has a unique handle `(b, q) ∈ t.elems`. -/
theorem Valid.visible_unique {t : TNode M} (hv : t.Valid M) {q : Point}
    (hq : q ∈ vertexFinset t.pts) :
    ∀ {b1 b2 : ℕ}, (b1, q) ∈ t.elems → (b2, q) ∈ t.elems → b1 = b2 := by
  induction t with
  | leaf xs =>
    obtain ⟨hch, _⟩ := hv
    have hnd : (xs.map Prod.snd).Nodup := by
      rw [hch]
      exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
    intro b1 b2 h1 h2
    obtain ⟨i, hi, he1⟩ := List.getElem_of_mem (List.mem_toFinset.mp h1)
    obtain ⟨j, hj, he2⟩ := List.getElem_of_mem (List.mem_toFinset.mp h2)
    have hget : (xs.map Prod.snd)[i]'(by simpa using hi) = (xs.map Prod.snd)[j]'(by simpa using hj) := by
      simp [he1, he2]
    have hij : i = j := by
      have hfin := List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) hget
      simpa using hfin
    subst hij
    exact congrArg Prod.fst (he1.symm.trans he2)
  | fork l r _ _ _ _ il ir =>
    obtain ⟨hl, hr, _, hdisV, _⟩ := hv
    rw [pts_fork] at hq
    intro b1 b2 h1 h2
    rcases mem_union.mp h1 with h1l | h1r <;> rcases mem_union.mp h2 with h2l | h2r
    · have hql : q ∈ vertexFinset l.pts :=
        visible_in_child subset_union_left (mem_image.mpr ⟨(b1, q), h1l, rfl⟩) hq
      exact il hl hql h1l h2l
    · exfalso
      have hql : q ∈ vertexFinset l.pts :=
        visible_in_child subset_union_left (mem_image.mpr ⟨(b1, q), h1l, rfl⟩) hq
      have hqr : q ∈ vertexFinset r.pts :=
        visible_in_child subset_union_right (mem_image.mpr ⟨(b2, q), h2r, rfl⟩) hq
      exact Finset.disjoint_left.mp hdisV hql hqr
    · exfalso
      have hql : q ∈ vertexFinset l.pts :=
        visible_in_child subset_union_left (mem_image.mpr ⟨(b2, q), h2l, rfl⟩) hq
      have hqr : q ∈ vertexFinset r.pts :=
        visible_in_child subset_union_right (mem_image.mpr ⟨(b1, q), h1r, rfl⟩) hq
      exact Finset.disjoint_left.mp hdisV hql hqr
    · have hqr : q ∈ vertexFinset r.pts :=
        visible_in_child subset_union_right (mem_image.mpr ⟨(b1, q), h1r, rfl⟩) hq
      exact ir hr hqr h1r h2r

theorem handleOf_mem {t : TNode M} {q : Point} (hq : q ∈ t.pts) :
    (t.handleOf q, q) ∈ t.elems := by
  obtain ⟨⟨b, q'⟩, hmem, hq'⟩ := mem_image.mp hq
  dsimp only at hq'; subst hq'
  have hex : ∃ b, (b, q') ∈ t.elems := ⟨b, hmem⟩
  simp only [handleOf, dite_eq_left hex]
  exact Classical.choose_spec hex

theorem Valid.handleOf_eq {t : TNode M} (hv : t.Valid M) {q : Point}
    (hq : q ∈ vertexFinset t.pts) {b : ℕ} (hb : (b, q) ∈ t.elems) :
    b = t.handleOf q :=
  hv.visible_unique hq hb (handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hq)))

theorem Valid.handleOf_injOn {t : TNode M} (hv : t.Valid M) :
    Set.InjOn t.handleOf (↑(vertexFinset t.pts) : Set Point) := by
  intro q1 hq1 q2 hq2 eq
  have h1 := handleOf_mem (t := t) (upperVertices_subset _ (mem_vertexFinset.mp (Finset.mem_coe.mp hq1)))
  have h2 := handleOf_mem (t := t) (upperVertices_subset _ (mem_vertexFinset.mp (Finset.mem_coe.mp hq2)))
  exact congrArg Prod.snd (hv.addr_unique h1 h2 eq)

theorem Valid.forkDir_eq_handleOf {l r : TNode M} {dir loc phiM ownM}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M) {q : Point}
    (hq : q ∈ vertexFinset (l.pts ∪ r.pts)) :
    (forkDir l r).base q = (TNode.fork l r dir loc phiM ownM).handleOf q := by
  dsimp only [forkDir]
  split_ifs with hql
  · have hm : (l.handleOf q, q) ∈ (TNode.fork l r dir loc phiM ownM).elems :=
      mem_union_left _ (handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hql)))
    exact Valid.handleOf_eq hv (by simpa using hq) hm
  · have hqU : q ∈ l.pts ∪ r.pts := upperVertices_subset _ (mem_vertexFinset.mp hq)
    have hqr_mem : q ∈ r.pts := (mem_union.mp hqU).resolve_left fun hl_mem =>
      hql (visible_in_child subset_union_left hl_mem hq)
    have hqr : q ∈ vertexFinset r.pts := visible_in_child subset_union_right hqr_mem hq
    have hm : (r.handleOf q, q) ∈ (TNode.fork l r dir loc phiM ownM).elems :=
      mem_union_right _ (handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqr)))
    exact Valid.handleOf_eq hv (by simpa using hq) hm

theorem Valid.forkDir_injOn {l r : TNode M} (hl : l.Valid M) (hr : r.Valid M)
    (hdisA : Disjoint l.addrs r.addrs) :
    Set.InjOn (forkDir l r).base (↑(vertexFinset l.pts ∪ vertexFinset r.pts) : Set Point) := by
  intro q1 hq1 q2 hq2 eq
  have hm1 := Finset.mem_coe.mp hq1
  have hm2 := Finset.mem_coe.mp hq2
  dsimp only [forkDir] at eq
  by_cases h1 : q1 ∈ vertexFinset l.pts <;> by_cases h2 : q2 ∈ vertexFinset l.pts
  · simp only [h1, h2, ↓reduceIte] at eq
    exact hl.handleOf_injOn (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) eq
  · simp only [h1, h2, ↓reduceIte] at eq
    exfalso
    have hr2 : q2 ∈ vertexFinset r.pts := (mem_union.mp hm2).resolve_left h2
    have ha1 : l.handleOf q1 ∈ l.addrs :=
      mem_image_of_mem Prod.fst (handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp h1)))
    have ha2 : r.handleOf q2 ∈ r.addrs :=
      mem_image_of_mem Prod.fst (handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hr2)))
    exact Finset.disjoint_left.mp hdisA ha1 (eq ▸ ha2)
  · simp only [h1, h2, ↓reduceIte] at eq
    exfalso
    have hr1 : q1 ∈ vertexFinset r.pts := (mem_union.mp hm1).resolve_left h1
    have ha1 : r.handleOf q1 ∈ r.addrs :=
      mem_image_of_mem Prod.fst (handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hr1)))
    have ha2 : l.handleOf q2 ∈ l.addrs :=
      mem_image_of_mem Prod.fst (handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp h2)))
    exact Finset.disjoint_left.mp hdisA ha2 (eq.symm ▸ ha1)
  · simp only [h1, h2, ↓reduceIte] at eq
    have hr1 : q1 ∈ vertexFinset r.pts := (mem_union.mp hm1).resolve_left h1
    have hr2 : q2 ∈ vertexFinset r.pts := (mem_union.mp hm2).resolve_left h2
    exact hr.handleOf_injOn (Finset.mem_coe.mpr hr1) (Finset.mem_coe.mpr hr2) eq

/-! ### Tagged `Form.Fits` and `Generated` -/

def RootOK (check strong : Bool) (c x : TNode M) : Prop :=
  check = true →
    c.proper = true ∧ x.proper = false ∧
    x.pts ⊆ vertexFinset (c.pts ∪ x.pts) ∧
    (strong = true → 2 * (vertexFinset (c.pts ∪ x.pts)).card ≤ (vertexFinset c.pts).card + 3 * x.pts.card)

def Fits : Form → Bool → TNode M → Prop
  | .leaf, _, .leaf _ => True
  | .branch check l r, strong, .fork a b _ _ _ _ =>
      Fits l true a ∧ Fits r true b ∧ RootOK check strong a b
  | _, _, _ => False

theorem Fits.weaken {f : Form} {t : TNode M} (h : Fits f true t) : Fits f false t := by
  cases f <;> cases t <;> try exact h
  exact ⟨h.1, h.2.1, fun c => ⟨(h.2.2 c).1, (h.2.2 c).2.1, (h.2.2 c).2.2.1, by simp⟩⟩

theorem Fits.proper_eq {f : Form} {t : TNode M} {b : Bool} (h : Fits f b t) :
    t.proper = f.proper := by
  cases f <;> cases t <;> first | rfl | contradiction

theorem Fits.settle {f : Form} {t : TNode M} (h : Fits f false t)
    (no : match f, t with
      | .branch true _ _, .fork a b _ _ _ _ => ¬ needsExtraction a.pts b.pts
      | _, _ => True) :
    Fits f true t := by
  cases f with
  | leaf => cases t <;> exact h
  | branch check l r =>
    cases t with
    | leaf => contradiction
    | fork a b _ _ _ _ =>
      refine ⟨h.1, h.2.1, fun hc => ?_⟩
      subst check
      obtain ⟨pa, pb, geom, _⟩ := h.2.2 rfl
      exact ⟨pa, pb, geom, fun _ => le_of_not_gt no⟩

theorem Fits.after_children {check strong : Bool} {l r : Form} {a b a' b' : TNode M}
    {dir dir' loc loc' phi phi' own own'}
    (old : Fits (.branch check l r) strong (.fork a b dir loc phi own))
    (al : Fits l true a') (br : Fits r true b')
    (subA : a'.pts ⊆ a.pts) (subB : b'.pts ⊆ b.pts) :
    Fits (.branch check l r) false (.fork a' b' dir' loc' phi' own') := by
  refine ⟨al, br, fun h => ?_⟩
  obtain ⟨pa, pb, outer, _⟩ := old.2.2 h
  refine ⟨al.proper_eq.trans (old.1.proper_eq.symm.trans pa),
    br.proper_eq.trans (old.2.1.proper_eq.symm.trans pb), ?_, by simp⟩
  intro p hp
  exact visible_in_child (union_subset_union subA subB) (mem_union_right _ hp) (outer (subB hp))

theorem Fits.after_side {d check strong : Bool} {l r : Form} {c c' sib : TNode M}
    {dir dir' loc loc' phi phi' own own'}
    (old : Fits (.branch check l r) strong (forkAt d c sib dir loc phi own))
    (newC : Fits (Form.side d l r) true c') (sub : c'.pts ⊆ c.pts) :
    Fits (.branch check l r) false (forkAt d c' sib dir' loc' phi' own') := by
  cases d
  · exact Fits.after_children old newC old.2.1 sub Subset.rfl
  · exact Fits.after_children old old.1 newC Subset.rfl sub

theorem Fits.child_fits {d check strong : Bool} {l r : Form} {c sib : TNode M}
    {dir loc phi own}
    (old : Fits (.branch check l r) strong (forkAt d c sib dir loc phi own)) :
    Fits (Form.side d l r) true c := by
  cases d
  · exact old.1
  · exact old.2.1

/-- Extractor leaf and left child are ALWAYS point-disjoint (not just address-disjoint)! -/
theorem extractor_disjoint_pts {l r : Form} {c x : TNode M} {dir loc phi own} {strong : Bool}
    (hv : (TNode.fork c x dir loc phi own).Valid M)
    (hf : Fits (.branch true l r) strong (.fork c x dir loc phi own)) :
    Disjoint c.pts x.pts := by
  obtain ⟨_, _, _, hdisV, _⟩ := hv
  obtain ⟨_, hxp, hsub, _⟩ := hf.2.2 rfl
  rw [Finset.disjoint_left]
  intro q hqc hqx
  have hqv : q ∈ vertexFinset (c.pts ∪ x.pts) := hsub hqx
  have hqVc : q ∈ vertexFinset c.pts := visible_in_child subset_union_left hqc hqv
  have hqVx : q ∈ vertexFinset x.pts := visible_in_child subset_union_right hqx hqv
  exact Finset.disjoint_left.mp hdisV hqVc hqVx

/-! ### Space & Entry Bounds (Exact mirror of `CheckedSpace.lean`) -/

theorem cache_space {t : TNode M} (hv : t.Valid M) :
    t.mergerSpace + M.C * (UpperChain t.pts).length ≤ M.C * (t.nodes + t.entries) := by
  induction t with
  | leaf xs =>
    obtain ⟨hch, _⟩ := hv
    have hlen : (UpperChain (TNode.leaf (M := M) xs).pts).length = xs.length := by
      rw [pts_leaf, ← hch, List.length_map]
    simp only [mergerSpace, nodes, entries, hlen, zero_add, Nat.mul_add]
    omega
  | fork l r dir loc phiM ownM il ir =>
    obtain ⟨hl, hr, _, _, hrep⟩ := hv
    have hown := M.live_space hrep
    change ownM.keys.card ≤ M.C * (1 + (UpperChain l.pts).length + (UpperChain r.pts).length) at hown
    specialize il hl; specialize ir hr
    simp only [mergerSpace, nodes, entries, pts_fork, chain_length, Nat.mul_add, Nat.mul_one] at *
    omega

theorem generated_entries {f : Form} {n : ℕ} (g : Generated f n) (t : TNode M)
    (hv : t.Valid M) (hf : Fits f true t) :
    t.nodes + 3 = 4 * n ∧ t.entries + 3 * (vertexFinset t.pts).card ≤ 7 * t.elems.card := by
  induction g generalizing t with
  | singleton =>
    cases t with
    | fork => contradiction
    | leaf xs =>
      obtain ⟨hch, _⟩ := hv
      have hlen : xs.length = (vertexFinset (TNode.leaf (M := M) xs).pts).card := by
        rw [pts_leaf, ← chain_length, ← hch, List.length_map]
      have hsub : vertexFinset (TNode.leaf (M := M) xs).pts ⊆ (TNode.leaf (M := M) xs).pts :=
        fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)
      have hpts_le : (TNode.leaf (M := M) xs).pts.card ≤ (TNode.leaf (M := M) xs).elems.card :=
        Finset.card_image_le
      have hbound := (card_le_card hsub).trans hpts_le
      simp only [nodes, entries]
      exact ⟨trivial, by omega⟩
  | @join l n r m lg rg ihL ihR =>
    cases t with
    | leaf => contradiction
    | fork c x dir loc phiM ownM =>
      cases c with
      | leaf => exact False.elim hf.1
      | fork a b dirC locC phiC ownC =>
        cases x with
        | fork => exact False.elim hf.2.1
        | leaf xs =>
          obtain ⟨vc, vx, hdisCX, _, _⟩ := hv
          obtain ⟨va, vb, hdisAB, _, _⟩ := vc
          obtain ⟨sizeA, entriesA⟩ := ihL a va hf.1.1
          obtain ⟨sizeB, entriesB⟩ := ihR b vb hf.1.2.1
          have density := (hf.2.2 rfl).2.2.2 rfl
          have hdisCX_e := Valid.disjoint_elems hdisCX
          have hdisAB_e := Valid.disjoint_elems hdisAB
          have hxlen : xs.length = (TNode.leaf (M := M) xs).pts.card := by
            have hnd : (xs.map Prod.snd).Nodup := by
              rw [vx.1]
              exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
            rw [pts_leaf, List.toFinset_card_of_nodup hnd, List.length_map]
          have hxpts_le : (TNode.leaf (M := M) xs).pts.card ≤ (TNode.leaf (M := M) xs).elems.card :=
            Finset.card_image_le
          have inner := (card_le_card (vertices_union_subset a.pts b.pts)).trans (card_union_le ..)
          simp only [nodes, entries, elems, pts_fork] at *
          rw [card_union_of_disjoint hdisCX_e, card_union_of_disjoint hdisAB_e]
          omega

theorem generated_weight_pos {f : Form} {n : ℕ} (g : Generated f n) : 1 ≤ n := by
  induction g with
  | singleton => omega
  | join _ _ ha hb => omega

/-! ### Tagged Credit & Potential Accounting -/

def liveAt (live : ℕ → Bool) (t : TNode M) (q : Point) : Bool := live (t.handleOf q)

def levelCredit (live : ℕ → Bool) (t : TNode M) : ℤ :=
  8 * ((t.liveElems live).card : ℤ) -
  4 * liveCount (t.liveAt live) (UpperChain t.pts) +
  4 * deadCount (t.liveAt live) (UpperChain t.pts)

def leafCredit (live : ℕ → Bool) (xs : List Elem) : ℤ :=
  2 * ((xs.filter (fun e => live e.1)).length : ℤ) +
  6 * ((xs.filter (fun e => !live e.1)).length : ℤ)

def credit (live : ℕ → Bool) : TNode M → ℤ
  | .leaf xs => levelCredit live (TNode.leaf (M := M) xs) + leafCredit live xs
  | .fork l r dir loc phiM ownM =>
      l.credit live + r.credit live + levelCredit live (.fork l r dir loc phiM ownM)

def internalCredit (live : ℕ → Bool) : TNode M → ℤ
  | .leaf _ => 0
  | .fork l r dir loc phiM ownM =>
      l.internalCredit live + r.internalCredit live + levelCredit live (.fork l r dir loc phiM ownM)

def totalCredit (live : ℕ → Bool) (t : TNode M) : ℤ :=
  t.credit live + 3 * t.internalCredit live

@[simp] theorem forkAt_totalCredit (live : ℕ → Bool) (d : Bool) (c sib : TNode M)
    (dir loc phiM ownM) :
    (forkAt d c sib dir loc phiM ownM).totalCredit live =
      c.totalCredit live + sib.totalCredit live +
      4 * levelCredit live (forkAt d c sib dir loc phiM ownM) := by
  cases d <;> simp [forkAt, totalCredit, credit, internalCredit] <;> ring

theorem levelCredit_nonneg (live : ℕ → Bool) (t : TNode M) :
    0 ≤ levelCredit live t := by
  have hsub : (((UpperChain t.pts).filter (t.liveAt live)).map (fun q => (t.handleOf q, q))).toFinset ⊆
      t.liveElems live := by
    intro e he
    rw [List.mem_toFinset, List.mem_map] at he
    obtain ⟨q, hq, rfl⟩ := he
    obtain ⟨hqU, hql⟩ := List.mem_filter.mp hq
    exact mem_filter.mpr ⟨handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hqU)), hql⟩
  have hnd : (((UpperChain t.pts).filter (t.liveAt live)).map (fun q => (t.handleOf q, q))).Nodup := by
    have hnd1 : ((UpperChain t.pts).filter (t.liveAt live)).Nodup :=
      ((upperChain_increasing t.pts).imp fun h e => h.ne (congrArg Prod.fst e)).filter _
    exact hnd1.map (fun _ _ h => congrArg Prod.snd h)
  have hle := card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at hle
  unfold levelCredit liveCount deadCount
  omega

theorem credit_nonneg (live : ℕ → Bool) (t : TNode M) :
    0 ≤ t.credit live := by
  induction t with
  | leaf xs =>
    have h1 := levelCredit_nonneg live (TNode.leaf (M := M) xs)
    unfold credit leafCredit
    omega
  | fork l r dir loc phiM ownM il ir =>
    have h1 := levelCredit_nonneg live (TNode.fork l r dir loc phiM ownM)
    unfold credit
    omega

theorem internalCredit_nonneg (live : ℕ → Bool) (t : TNode M) :
    0 ≤ t.internalCredit live := by
  induction t with
  | leaf _ => exact le_rfl
  | fork l r dir loc phiM ownM il ir =>
    have h1 := levelCredit_nonneg live (TNode.fork l r dir loc phiM ownM)
    unfold internalCredit
    omega

theorem totalCredit_nonneg (live : ℕ → Bool) (t : TNode M) :
    0 ≤ t.totalCredit live := by
  have h1 := credit_nonneg live t
  have h2 := internalCredit_nonneg live t
  unfold totalCredit
  omega

/-! ### Marking a live internal base address -/

def markAddr (live : ℕ → Bool) (b : ℕ) (x : ℕ) : Bool :=
  if x = b then false else live x

private theorem count_mark_list {f f' : Point → Bool} {L : List Point} (hnd : L.Nodup)
    (hagree : ∀ q ∈ L, f' q = f q ∨ (f q = true ∧ f' q = false))
    (huniq : ∀ q1 ∈ L, ∀ q2 ∈ L, f' q1 ≠ f q1 → f' q2 ≠ f q2 → q1 = q2) :
    (∀ q ∈ L, f' q = f q) ∨
    (∃ q ∈ L, f q = true ∧ f' q = false ∧
      liveCount f' L = liveCount f L - 1 ∧ deadCount f' L = deadCount f L + 1) := by
  induction L with
  | nil => exact .inl (fun _ h => by cases h)
  | cons x xs ih =>
    obtain ⟨hxNot, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hfx : f' x = f x
    · rcases ih hnd' (fun q hq => hagree q (.tail _ hq))
        (fun q1 h1 q2 h2 => huniq q1 (.tail _ h1) q2 (.tail _ h2)) with hall | ⟨q, hq, hft, hff, hl, hd⟩
      · exact .inl (fun q hqm => (List.mem_cons.mp hqm).elim (fun e => e ▸ hfx) (hall q))
      · refine .inr ⟨q, .tail _ hq, hft, hff, ?_, ?_⟩
        · cases hx : f x <;> simp [liveCount, hx, hfx] at hl ⊢ <;> omega
        · cases hx : f x <;> simp [deadCount, hx, hfx] at hd ⊢ <;> omega
    · have hcase := (hagree x (.head _)).resolve_left hfx
      have hrest : ∀ q ∈ xs, f' q = f q := by
        intro q hq
        by_contra hne
        exact hxNot ((huniq x (.head _) q (.tail _ hq) hfx hne) ▸ hq)
      have hlc : liveCount f' xs = liveCount f xs := by
        unfold liveCount; rw [List.filter_congr (fun q hq => hrest q hq)]
      have hdc : deadCount f' xs = deadCount f xs := by
        unfold deadCount; rw [List.filter_congr (fun q hq => by rw [hrest q hq])]
      refine .inr ⟨x, .head _, hcase.1, hcase.2, ?_, ?_⟩
      · simp [liveCount, hcase.1, hcase.2] at hlc ⊢; omega
      · simp [deadCount, hcase.1, hcase.2] at hdc ⊢; omega

theorem levelCredit_mark (live : ℕ → Bool) {t : TNode M} (hv : t.Valid M)
    {b : ℕ} (halive : live b = true) :
    levelCredit (markAddr live b) t ≤ levelCredit live t := by
  have hnd : (UpperChain t.pts).Nodup :=
    (upperChain_increasing t.pts).imp fun h e => h.ne (congrArg Prod.fst e)
  have hagree : ∀ q ∈ UpperChain t.pts,
      t.liveAt (markAddr live b) q = t.liveAt live q ∨
      (t.liveAt live q = true ∧ t.liveAt (markAddr live b) q = false) := by
    intro q _
    by_cases eq : t.handleOf q = b
    · right; simp [liveAt, markAddr, eq, halive]
    · left; simp [liveAt, markAddr, eq]
  have huniq : ∀ q1 ∈ UpperChain t.pts, ∀ q2 ∈ UpperChain t.pts,
      t.liveAt (markAddr live b) q1 ≠ t.liveAt live q1 →
      t.liveAt (markAddr live b) q2 ≠ t.liveAt live q2 → q1 = q2 := by
    intro q1 h1 q2 h2 hne1 hne2
    have e1 : t.handleOf q1 = b := by
      by_contra hc; exact hne1 (by simp [liveAt, markAddr, hc])
    have e2 : t.handleOf q2 = b := by
      by_contra hc; exact hne2 (by simp [liveAt, markAddr, hc])
    exact hv.handleOf_injOn
      (Finset.mem_coe.mpr (mem_vertexFinset.mpr (mem_upperChain.mp h1)))
      (Finset.mem_coe.mpr (mem_vertexFinset.mpr (mem_upperChain.mp h2)))
      (e1.trans e2.symm)
  rcases count_mark_list hnd hagree huniq with hall | ⟨q, hq, hft, hff, hlc, hdc⟩
  · have hlc : liveCount (t.liveAt (markAddr live b)) (UpperChain t.pts) =
        liveCount (t.liveAt live) (UpperChain t.pts) := by
      unfold liveCount; rw [List.filter_congr (fun q hq => hall q hq)]
    have hdc : deadCount (t.liveAt (markAddr live b)) (UpperChain t.pts) =
        deadCount (t.liveAt live) (UpperChain t.pts) := by
      unfold deadCount; rw [List.filter_congr (fun q hq => by rw [hall q hq])]
    have hsub : t.liveElems (markAddr live b) ⊆ t.liveElems live := by
      intro e he
      obtain ⟨hme, hle⟩ := mem_filter.mp he
      by_cases eq : e.1 = b
      · simp [markAddr, eq] at hle
      · exact mem_filter.mpr ⟨hme, by simpa [markAddr, eq] using hle⟩
    have hcard := card_le_card hsub
    unfold levelCredit; rw [hlc, hdc]; omega
  · have hhb : t.handleOf q = b := by
      by_contra hc
      have hsame : t.liveAt (markAddr live b) q = t.liveAt live q := by simp [liveAt, markAddr, hc]
      rw [hft, hff] at hsame
      exact Bool.false_ne_true hsame
    have hmem : (b, q) ∈ t.liveElems live := by
      rw [← hhb]
      exact mem_filter.mpr ⟨handleOf_mem (upperVertices_subset _ (mem_upperChain.mp hq)), by simpa [hhb] using halive⟩
    have hsub : t.liveElems (markAddr live b) ⊆ (t.liveElems live).erase (b, q) := by
      intro e he
      obtain ⟨hme, hle⟩ := mem_filter.mp he
      by_cases eq : e.1 = b
      · simp [markAddr, eq] at hle
      · exact mem_erase.mpr ⟨fun h => eq (congrArg Prod.fst h),
          mem_filter.mpr ⟨hme, by simpa [markAddr, eq] using hle⟩⟩
    have hcard := (card_le_card hsub).trans_eq (Finset.card_erase_of_mem hmem)
    have hpos : 1 ≤ (t.liveElems live).card := Finset.one_le_card.mpr ⟨(b, q), hmem⟩
    unfold levelCredit; rw [hlc, hdc]; omega

private theorem leafCredit_mark (live : ℕ → Bool) (xs : List Elem) (hnd : (xs.map Prod.fst).Nodup)
    {b : ℕ} (halive : live b = true) :
    leafCredit (markAddr live b) xs ≤
      leafCredit live xs + (if b ∈ (TNode.leaf (M := M) xs).addrs then 4 else 0) := by
  induction xs with
  | nil => simp [leafCredit, addrs, elems]
  | cons e es ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hih := ih hnd'
    by_cases eq : e.1 = b
    · have hnotA : b ∉ (TNode.leaf (M := M) es).addrs := by
        intro hm; rw [addrs, elems] at hm; obtain ⟨x, hx, hx1⟩ := mem_image.mp hm
        exact hnot (List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, hx1.trans eq.symm⟩)
      have hinA : b ∈ (TNode.leaf (M := M) (e :: es)).addrs := by
        rw [addrs, elems]; exact mem_image.mpr ⟨e, List.mem_toFinset.mpr (.head _), eq⟩
      simp only [hnotA, hinA, ↓reduceIte] at hih ⊢
      have h1 : live e.1 = true := eq ▸ halive
      have h2 : markAddr live b e.1 = false := by simp [markAddr, eq]
      simp only [leafCredit, List.filter_cons, h1, h2, Bool.not_true, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one] at hih ⊢
      omega
    · have hmemEq : (b ∈ (TNode.leaf (M := M) (e :: es)).addrs) ↔ b ∈ (TNode.leaf (M := M) es).addrs := by
        simp [addrs, elems, Ne.symm eq]
      rw [if_congr hmemEq rfl rfl]
      have hm : markAddr live b e.1 = live e.1 := by simp [markAddr, eq]
      cases hle : live e.1 <;>
        simp only [leafCredit, List.filter_cons, hm, hle, Bool.not_true, Bool.not_false,
          ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one] at hih ⊢ <;>
        omega

theorem mark_credit_bound (live : ℕ → Bool) {t : TNode M} (hv : t.Valid M)
    {b : ℕ} (halive : live b = true) :
    t.credit (markAddr live b) ≤ t.credit live + (if b ∈ t.addrs then 4 else 0) ∧
    t.internalCredit (markAddr live b) ≤ t.internalCredit live := by
  induction t with
  | leaf xs =>
    have hlv := levelCredit_mark live hv halive
    have hleaf := leafCredit_mark (M := M) live xs hv.2 halive
    exact ⟨by unfold credit; omega, le_rfl⟩
  | fork l r dir loc phiM ownM il ir =>
    have hlv := levelCredit_mark live hv halive
    obtain ⟨hl, hr, hdisA, _, _⟩ := hv
    obtain ⟨cl, intl⟩ := il hl
    obtain ⟨cr, intr⟩ := ir hr
    have hsum : (if b ∈ l.addrs then (4 : ℤ) else 0) + (if b ∈ r.addrs then 4 else 0) ≤
        if b ∈ l.addrs ∪ r.addrs then 4 else 0 := by
      by_cases hbl : b ∈ l.addrs
      · have hnbr : b ∉ r.addrs := Finset.disjoint_left.mp hdisA hbl
        simp [hbl, hnbr]
      · by_cases hbr : b ∈ r.addrs <;> simp [hbl, hbr]
    refine ⟨?_, ?_⟩
    · unfold credit; rw [addrs_fork]; omega
    · unfold internalCredit; omega

theorem mark_totalCredit_bound (live : ℕ → Bool) {t : TNode M} (hv : t.Valid M)
    {b : ℕ} (halive : live b = true) :
    t.totalCredit (markAddr live b) ≤ t.totalCredit live + 4 := by
  obtain ⟨hc, hi⟩ := mark_credit_bound live hv halive
  unfold totalCredit
  split_ifs at hc <;> omega

/-! ### Tagged Removal & Credit Drop -/

/-- A root subtree has all visible vertices live. -/
def RootLive (live : ℕ → Bool) (t : TNode M) : Prop :=
  ∀ q ∈ vertexFinset t.pts, t.liveAt live q = true

theorem RootLive.chain_eq_livePts {live : ℕ → Bool} {t : TNode M}
    (hr : RootLive live t) : UpperChain t.pts = UpperChain (t.livePts live) := by
  have hsub : t.livePts live ⊆ t.pts := image_subset_image (filter_subset ..)
  have hverts : vertexFinset t.pts ⊆ t.livePts live := by
    intro q hq
    have hm := handleOf_mem (t := t) (upperVertices_subset _ (mem_vertexFinset.mp hq))
    exact mem_image.mpr ⟨(t.handleOf q, q), mem_filter.mpr ⟨hm, hr q hq⟩, rfl⟩
  have hcl := closure_eq_of_vertices_live hsub hverts
  have hvEq : vertexFinset t.pts = vertexFinset (t.livePts live) := by
    ext q; simp only [mem_vertexFinset, upperVertices, hcl]
  unfold UpperChain
  rw [hvEq]

/-- Tagged physical removal of a visible point `p ∈ UpperChain s.pts`. -/
structure TRemoval (live : ℕ → Bool) (s t : TNode M) (p : Point) : Prop where
  subset : t.elems ⊆ s.elems
  absent : p ∉ t.pts
  preserve : ∀ e ∈ s.elems, e.2 ≠ p → (live e.1 = true ∨ e.2 ∈ vertexFinset s.pts) → e ∈ t.elems

theorem TRemoval.pts_subset {live : ℕ → Bool} {s t : TNode M} {p : Point}
    (r : TRemoval live s t p) : t.pts ⊆ s.pts :=
  image_subset_image r.subset

theorem TRemoval.addrs_subset {live : ℕ → Bool} {s t : TNode M} {p : Point}
    (r : TRemoval live s t p) : t.addrs ⊆ s.addrs :=
  image_subset_image r.subset

theorem TRemoval.splice {live : ℕ → Bool} {s t : TNode M} {p : Point}
    (r : TRemoval live s t p) {A B : List Point} (old : UpperChain s.pts = A ++ p :: B) :
    UpperChain t.pts = A ++ newlyVisible s.pts t.pts ++ B := by
  apply chain_splice r.absent (upperClosure_mono r.pts_subset)
  intro q hq hne
  have hm := handleOf_mem (t := s) (upperVertices_subset _ (mem_vertexFinset.mp hq))
  exact mem_image.mpr ⟨(s.handleOf q, q), r.preserve _ hm hne (.inr hq), rfl⟩
  exact old

theorem TRemoval.union {live : ℕ → Bool} {c c' sib : TNode M} {p : Point}
    {d : Bool} {dir dir' loc loc' phi phi' own own'}
    (r : TRemoval live c c' p) (hnot : p ∉ sib.pts) :
    TRemoval live (forkAt d c sib dir loc phi own) (forkAt d c' sib dir' loc' phi' own') p := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [forkAt_elems]; exact union_subset_union_left r.subset
  · simp only [forkAt_pts, mem_union]; exact fun h => h.elim r.absent hnot
  · intro e he hne hor
    simp only [forkAt_elems, mem_union] at he ⊢
    rcases he with hc | hsib
    · refine .inl (r.preserve e hc hne (hor.imp_right fun hv => ?_))
      rw [forkAt_pts] at hv
      exact visible_in_child subset_union_left (mem_image.mpr ⟨e, hc, rfl⟩) hv
    · exact .inr hsib

theorem TRemoval.after_clean {live : ℕ → Bool} {s t u : TNode M} {p : Point}
    (r : TRemoval live s t p) {A B R : List Point}
    (before : UpperChain s.pts = A ++ p :: B)
    (after : UpperChain u.pts = A ++ R ++ B)
    (sub : u.elems ⊆ t.elems)
    (keep : ∀ e ∈ t.elems, live e.1 = true → e ∈ u.elems)
    (hvt : t.Valid M) :
    TRemoval live s u p ∧ R = newlyVisible s.pts u.pts := by
  have d : TRemoval live s u p := by
    refine ⟨sub.trans r.subset, fun hp => r.absent (image_subset_image sub hp), ?_⟩
    intro e he hne hor
    rcases hor with halive | hvis
    · exact keep e (r.preserve e he hne (.inl halive)) halive
    · have hmem : e.2 ∈ UpperChain u.pts := by
        have hve := mem_upperChain.mpr (mem_vertexFinset.mp hvis)
        rw [before] at hve
        rw [after]
        simpa only [List.mem_append, List.mem_cons, hne, false_or] using
          (show (e.2 ∈ A ∨ e.2 ∈ R) ∨ e.2 ∈ B from
            (List.mem_append.mp hve).elim (fun h => .inl (.inl h))
              (fun h => .inr ((List.mem_cons.mp h).resolve_left hne)))
      have hu_mem := handleOf_mem (t := u) (upperVertices_subset _ (mem_upperChain.mp hmem))
      have ht_e := r.preserve e he hne (.inr hvis)
      have hqt : e.2 ∈ vertexFinset t.pts :=
        visible_in_child r.pts_subset (mem_image.mpr ⟨e, ht_e, rfl⟩) hvis
      have heq := hvt.visible_unique hqt ht_e (sub hu_mem)
      have : e = (u.handleOf e.2, e.2) := Prod.ext heq rfl
      rw [this]; exact hu_mem
  have eq := after.symm.trans (d.splice before)
  exact ⟨d, List.append_cancel_left (List.append_cancel_right eq)⟩

theorem TRemoval.legal_call {live : ℕ → Bool} {c c' sib : TNode M} {p : Point}
    (r : TRemoval live c c' p) (d : Bool)
    (hit : p ∈ UpperChain (c.pts ∪ sib.pts)) (present : p ∈ c.pts) :
    let I := inputsAt d c.pts sib.pts
    let L := newlyVisible c.pts c'.pts
    LegalReplace I d p L ∧ I.replace d p L = inputsAt d c'.pts sib.pts := by
  have h := parent_call (T := c'.pts) hit present r.absent (upperClosure_mono r.pts_subset)
    (fun q hq hne => by
      have hm := handleOf_mem (t := c) (upperVertices_subset _ (mem_vertexFinset.mp hq))
      exact mem_image.mpr ⟨(c.handleOf q, q), r.preserve _ hm hne (.inr hq), rfl⟩)
  obtain ⟨legal, rep, _⟩ := h
  cases d with
  | false => exact ⟨legal, rep⟩
  | true =>
    have side : Merger.splice p (newlyVisible c.pts c'.pts) (UpperChain c.pts) = UpperChain c'.pts :=
      congrArg Inputs.left rep
    have eq : (inputsAt true c.pts sib.pts).replace true p (newlyVisible c.pts c'.pts) =
        inputsAt true c'.pts sib.pts := by
      simp [inputsAt, Inputs.replace, Inputs.write, Inputs.side, side]
    refine ⟨⟨legal.present, by simpa using hit, ?_, ?_⟩, eq⟩
    · rw [eq]; simp [inputsAt, Inputs.Legal]
    · exact legal.shrinking

/-- Exact `levelCredit` difference for a tagged `TRemoval`. -/
theorem levelCredit_remove {live : ℕ → Bool} {s t : TNode M} {p : Point}
    (hvs : s.Valid M)
    (del : TRemoval live s t p) (hit : p ∈ UpperChain s.pts) :
    let R := newlyVisible s.pts t.pts
    levelCredit live t + 4 * liveCount (t.liveAt live) R + 4 =
      levelCredit live s + 4 * deadCount (t.liveAt live) R := by
  have hvp : p ∈ vertexFinset s.pts := mem_vertexFinset.mpr (mem_upperChain.mp hit)
  have hpmem : (s.handleOf p, p) ∈ s.elems :=
    handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hvp))
  have hliveEq : t.liveElems live = (s.liveElems live).erase (s.handleOf p, p) := by
    ext e
    simp only [liveElems, mem_filter, mem_erase]
    constructor
    · rintro ⟨he, hl⟩
      refine ⟨fun eq => del.absent (mem_image.mpr ⟨e, he, congrArg Prod.snd eq⟩), del.subset he, hl⟩
    · rintro ⟨hne, he, hl⟩
      have hneP : e.2 ≠ p := fun eq => by
        have he' : (e.1, p) ∈ s.elems := by rwa [← eq]
        have hb := hvs.visible_unique hvp he' hpmem
        exact hne (Prod.ext hb eq)
      exact ⟨del.preserve e he hneP (.inl hl), hl⟩
  obtain ⟨A, B, cut⟩ := List.append_of_mem hit
  have newC := del.splice cut
  have hagreeAB : ∀ q ∈ A ++ B, t.liveAt live q = s.liveAt live q := by
    intro q hq
    have hqS : q ∈ UpperChain s.pts := by rw [cut]; simp [List.mem_append] at hq ⊢; tauto
    have hqT : q ∈ UpperChain t.pts := by rw [newC]; simp [List.mem_append] at hq ⊢; tauto
    have hmT := handleOf_mem (t := t) (upperVertices_subset _ (mem_upperChain.mp hqT))
    have heq := hvs.handleOf_eq (mem_vertexFinset.mpr (mem_upperChain.mp hqS)) (del.subset hmT)
    simp [liveAt, heq]
  have hLA : liveCount (t.liveAt live) A = liveCount (s.liveAt live) A := by
    unfold liveCount; rw [List.filter_congr (fun q hq => hagreeAB q (List.mem_append_left _ hq))]
  have hDA : deadCount (t.liveAt live) A = deadCount (s.liveAt live) A := by
    unfold deadCount; rw [List.filter_congr (fun q hq => by rw [hagreeAB q (List.mem_append_left _ hq)])]
  have hLB : liveCount (t.liveAt live) B = liveCount (s.liveAt live) B := by
    unfold liveCount; rw [List.filter_congr (fun q hq => hagreeAB q (List.mem_append_right _ hq))]
  have hDB : deadCount (t.liveAt live) B = deadCount (s.liveAt live) B := by
    unfold deadCount; rw [List.filter_congr (fun q hq => by rw [hagreeAB q (List.mem_append_right _ hq)])]
  dsimp only
  unfold levelCredit
  rw [hliveEq, newC, cut]
  simp only [liveCount, deadCount, List.filter_append, List.length_append, Nat.cast_add] at hLA hDA hLB hDB ⊢
  rw [hLA, hDA, hLB, hDB]
  cases status : live (s.handleOf p) with
  | true =>
    have hpos : (s.handleOf p, p) ∈ s.liveElems live := mem_filter.mpr ⟨hpmem, status⟩
    have hcard := card_erase_add_one hpos
    simp [liveAt, status]
    omega
  | false =>
    have hneg : (s.handleOf p, p) ∉ s.liveElems live := by simp [liveElems, status]
    rw [erase_eq_of_notMem hneg]
    simp [liveAt, status]
    ring

/-! ### Join Credit & Extractor Rebuild Credit -/

theorem levelCredit_visible_live (live : ℕ → Bool) {t : TNode M}
    (hr : RootLive live t) :
    levelCredit live t ≤ 8 * ((t.liveElems live).card : ℤ) := by
  have hempty : (UpperChain t.pts).filter (fun p => !(t.liveAt live p)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    simp [hr q (mem_vertexFinset.mpr (mem_upperChain.mp hq))]
  unfold levelCredit liveCount deadCount
  rw [hempty]
  simp

theorem leaf_credit_value (live : ℕ → Bool) {xs : List Elem} (hv : (TNode.leaf (M := M) xs).Valid M) :
    (TNode.leaf (M := M) xs).credit live =
      6 * (xs.length : ℤ) + 4 * ((xs.filter (fun e => !live e.1)).length : ℤ) := by
  have hpts : UpperChain (TNode.leaf (M := M) xs).pts = xs.map Prod.snd := by
    rw [pts_leaf, hv.1.symm]
  have hnd : (xs.map Prod.snd).Nodup := by
    rw [hv.1]
    exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
  have hliveMap : (UpperChain (TNode.leaf (M := M) xs).pts).filter (TNode.liveAt live (TNode.leaf (M := M) xs)) =
      (xs.filter (fun e => live e.1)).map Prod.snd := by
    rw [hpts, List.filter_map]
    congr 1
    apply List.filter_congr
    intro e he
    have hqv : e.2 ∈ vertexFinset (TNode.leaf (M := M) xs).pts :=
      mem_vertexFinset.mpr (mem_upperChain.mp (hpts ▸ List.mem_map_of_mem he))
    have heq := hv.handleOf_eq hqv (List.mem_toFinset.mpr he)
    simp [Function.comp_apply, liveAt, ← heq]
  have hdeadMap : (UpperChain (TNode.leaf (M := M) xs).pts).filter (fun q => !(TNode.liveAt live (TNode.leaf (M := M) xs) q)) =
      (xs.filter (fun e => !live e.1)).map Prod.snd := by
    rw [hpts, List.filter_map]
    congr 1
    apply List.filter_congr
    intro e he
    have hqv : e.2 ∈ vertexFinset (TNode.leaf (M := M) xs).pts :=
      mem_vertexFinset.mpr (mem_upperChain.mp (hpts ▸ List.mem_map_of_mem he))
    have heq := hv.handleOf_eq hqv (List.mem_toFinset.mpr he)
    simp [Function.comp_apply, liveAt, ← heq]
  have hndXs : xs.Nodup := List.Nodup.of_map Prod.snd hnd
  have hliveCard : ((TNode.leaf (M := M) xs).liveElems live).card = (xs.filter (fun e => live e.1)).length := by
    have heq : (TNode.leaf (M := M) xs).liveElems live = (xs.filter (fun e => live e.1)).toFinset := by
      ext e; simp [liveElems, elems]
    rw [heq, List.toFinset_card_of_nodup (hndXs.filter _)]
  have hpart : (xs.filter (fun e => live e.1)).length + (xs.filter (fun e => !live e.1)).length = xs.length := by
    clear hv hpts hnd hliveMap hdeadMap hndXs hliveCard
    induction xs with
    | nil => rfl
    | cons e es ih => cases h : live e.1 <;> simp [h] <;> omega
  unfold credit levelCredit leafCredit liveCount deadCount
  rw [hliveMap, hdeadMap, List.length_map, List.length_map, hliveCard]
  omega

theorem extractor_leaf_credit_bound (live : ℕ → Bool) {xs ys : List Elem}
    (hvx : (TNode.leaf (M := M) xs).Valid M) (hvy : (TNode.leaf (M := M) ys).Valid M)
    (P : Finset Elem) (heq : ys.toFinset = xs.toFinset ∪ P) :
    (TNode.leaf (M := M) ys).credit live ≤ (TNode.leaf (M := M) xs).credit live + 10 * (P.card : ℤ) := by
  rw [leaf_credit_value live hvx, leaf_credit_value live hvy]
  have hndX : xs.Nodup := List.Nodup.of_map Prod.fst hvx.2
  have hndY : ys.Nodup := List.Nodup.of_map Prod.fst hvy.2
  have hlenX : xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hndX).symm
  have hlenY : ys.length = ys.toFinset.card := (List.toFinset_card_of_nodup hndY).symm
  have hdX : (xs.filter (fun e => !live e.1)).length = (xs.toFinset.filter (fun e => live e.1 = false)).card := by
    have e : (xs.filter (fun e => !live e.1)).toFinset = xs.toFinset.filter (fun e => live e.1 = false) := by
      ext a; simp
    rw [← e, List.toFinset_card_of_nodup (hndX.filter _)]
  have hdY : (ys.filter (fun e => !live e.1)).length = (ys.toFinset.filter (fun e => live e.1 = false)).card := by
    have e : (ys.filter (fun e => !live e.1)).toFinset = ys.toFinset.filter (fun e => live e.1 = false) := by
      ext a; simp
    rw [← e, List.toFinset_card_of_nodup (hndY.filter _)]
  rw [hlenX, hlenY, hdX, hdY, heq, filter_union]
  have h1 := card_union_le xs.toFinset P
  have h2 := card_union_le (xs.toFinset.filter (fun e => live e.1 = false)) (P.filter (fun e => live e.1 = false))
  have h3 := card_le_card (filter_subset (fun e : Elem => live e.1 = false) P)
  omega

theorem levelCredit_relocate (live : ℕ → Bool) {s t : TNode M} (hvs : s.Valid M)
    (hchain : UpperChain t.pts = UpperChain s.pts)
    (hsub : t.elems ⊆ s.elems)
    (hkeep : ∀ e ∈ s.elems, live e.1 = true → e ∈ t.elems) :
    levelCredit live t = levelCredit live s := by
  have hlive : t.liveElems live = s.liveElems live := by
    ext e; simp only [liveElems, mem_filter]
    exact ⟨fun h => ⟨hsub h.1, h.2⟩, fun h => ⟨hkeep e h.1 h.2, h.2⟩⟩
  have hagree : ∀ q ∈ UpperChain t.pts, t.liveAt live q = s.liveAt live q := by
    intro q hq
    have hmT := handleOf_mem (t := t) (upperVertices_subset _ (mem_upperChain.mp hq))
    have hqS : q ∈ vertexFinset s.pts := mem_vertexFinset.mpr (mem_upperChain.mp (hchain ▸ hq))
    have heq := hvs.handleOf_eq hqS (hsub hmT)
    simp [liveAt, heq]
  have hlc : liveCount (t.liveAt live) (UpperChain t.pts) = liveCount (s.liveAt live) (UpperChain s.pts) := by
    unfold liveCount; rw [List.filter_congr (fun q hq => hagree q hq), hchain]
  have hdc : deadCount (t.liveAt live) (UpperChain t.pts) = deadCount (s.liveAt live) (UpperChain s.pts) := by
    unfold deadCount; rw [List.filter_congr (fun q hq => by rw [hagree q hq]), hchain]
  unfold levelCredit; rw [hlive, hlc, hdc]

/-! ### Peak-Space Inductive Algebra (`OwnPeak`)

Every subtree `t` with `Generated f n` satisfies:
`liveOwnSpace t ≤ baseNodes * n + baseEntries * t.entries`
and during deletion, peak space of `t`'s own subheap + call stack satisfies
`OwnPeak ≤ K * n + L * t.elems.card - α * (vertexFinset t.pts).card`. -/

theorem visible_shrink_bound {s t : TNode M} (hsub : t.elems ⊆ s.elems) :
    (vertexFinset s.pts).card ≤ (s.elems.card - t.elems.card) + (vertexFinset t.pts).card := by
  have hcard : t.elems.card ≤ s.elems.card := card_le_card hsub
  have hsub' : (vertexFinset s.pts).image (fun q => (s.handleOf q, q)) ⊆
      (s.elems \ t.elems) ∪ (vertexFinset t.pts).image (fun q => (s.handleOf q, q)) := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    have hmS := handleOf_mem (t := s) (upperVertices_subset _ (mem_vertexFinset.mp hq))
    by_cases hmT : (s.handleOf q, q) ∈ t.elems
    · refine mem_union_right _ (mem_image.mpr ⟨q, ?_, rfl⟩)
      exact visible_in_child (image_subset_image hsub) (mem_image.mpr ⟨_, hmT, rfl⟩) hq
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hmS, hmT⟩)
  have h1 : ((vertexFinset s.pts).image (fun q => (s.handleOf q, q))).card = (vertexFinset s.pts).card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  have h2 : ((vertexFinset t.pts).image (fun q => (s.handleOf q, q))).card ≤ (vertexFinset t.pts).card :=
    Finset.card_image_le
  have h3 := (card_le_card hsub').trans (card_union_le ..)
  rw [h1, Finset.card_sdiff_of_subset hsub] at h3
  omega

/-- Key algebraic step closing the inductive `OwnPeak` bound for a proper fork `t = fork (fork a b) X`
when recursing into child `a'` (after `a` shrunk to `a'`, `b` shrunk to `b'`). -/
theorem peak_fork_step {K L α β c0 c1 c3 na nb ea ea' eb eb' ex va va' vb vt : ℕ}
    (hsubA : ea' ≤ ea) (hsubB : eb' ≤ eb)
    (hva' : va' ≤ ea') (hvb : vb ≤ eb')
    (hdens : 2 * vt ≤ va + vb + 3 * ex)
    (hshrink : va ≤ (ea - ea') + va')
    (hα : 2 * β ≤ α)
    (hL : 2 * α + 7 * c1 + c3 ≤ L)
    (hK : 4 * c0 + c3 ≤ K)
    (hnb : 1 ≤ nb) :
    (K * na + L * ea' - α * va') + (4 * c0 * nb + 7 * c1 * eb') +
      (c3 + β * va' + β * vb + β * ex + β * (ea - ea')) + α * vt ≤
    K * (na + nb) + L * (ea + eb + ex) := by
  have hαva : α * va' ≤ L * ea' := Nat.mul_le_mul (by omega) hva'
  zify [hsubA, show α * va' ≤ K * na + L * ea' by omega]
  zify [hsubA] at hshrink
  zify at hsubB hva' hvb hdens hα hL hK hnb
  nlinarith

end TNode
end DCH.Unified.JoinDelete
