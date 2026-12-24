module

public import DCH.JoinDelete
import Mathlib.Tactic

/-! Physical ownership and extractor reestablishment (§3.2). A batch of
physical removals preserves the leaf shape. The logical recursion defines
which records each visited extractor moves to its right-hand leaf. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset

/-- Invariants that hold immediately before checking the density condition. -/
def Tree.Owned : Tree → Prop
  | .leaf _ => True
  | .join l r X => l.Owned ∧ r.Owned ∧ Disjoint l.stored r.stored ∧
    Disjoint (l.stored ∪ r.stored) X ∧ X ⊆ vertexFinset ((l.stored ∪ r.stored) ∪ X)

theorem Tree.Valid.owned {t : Tree} (h : t.Valid) : t.Owned := by
  induction t with
  | leaf p => trivial
  | join l r X il ir =>
    obtain ⟨hl,hr,hd,hx,hv,_⟩ := h
    exact ⟨il hl,ir hr,hd,hx,hv⟩

/-- A node retains all current ownership when it passes the extractor check.
On failure it transfers the propagated vertices only. -/
def moves (C X : Finset Point) : Finset Point :=
  let V := vertexFinset (C ∪ X)
  if 2*V.card ≤ (vertexFinset C).card+3*X.card then ∅ else vertexFinset C ∩ V

private theorem transfer_spec (C X : Finset Point) (hd : Disjoint C X)
    (hx : X ⊆ vertexFinset (C ∪ X)) :
    let P := moves C X
    let R := C \ P
    let E := X ∪ P
    R ∪ E = C ∪ X ∧ Disjoint R E ∧ E ⊆ vertexFinset (R ∪ E) ∧
      2*(vertexFinset (R ∪ E)).card ≤ (vertexFinset R).card+3*E.card := by
  dsimp only [moves]
  split
  next le => simpa using And.intro hd (And.intro hx le)
  next gt =>
    obtain ⟨he,hx',hd'⟩ := extract_relocate C X hd hx
    refine ⟨he,hd',?_,?_⟩
    · rw [he,hx']
    · rw [he,hx']
      omega

/-- The restricted tree has exactly the requested physical inputs. Retained
roots and their children can be empty, and all MakeSet leaves persist. -/
def Tree.repair (K : Finset Point) : Tree → Tree
  | .leaf p => .leaf (p.filter (fun q => decide (q ∈ K)))
  | .join l r X =>
    let C := (l.stored ∪ r.stored) ∩ K
    let E := X ∩ K
    let P := moves C E
    .join (l.repair (K \ P)) (r.repair (K \ P)) (E ∪ P)

theorem repair_correct (t : Tree) (ht : t.Owned) (K : Finset Point) :
    (t.repair K).stored = t.stored ∩ K ∧ (t.repair K).Valid := by
  induction t generalizing K with
  | leaf p =>
    cases p with
    | none => simp [Tree.repair,Tree.stored,Tree.Valid]
    | some p =>
      by_cases hp : p ∈ K <;> simp [Tree.repair,Tree.Valid,Tree.stored,hp,Option.filter]
  | join l r X il ir =>
    let C := (l.stored ∪ r.stored) ∩ K
    let E := X ∩ K
    let V := (l.stored ∪ r.stored) ∪ X
    let P := moves C E
    obtain ⟨ol,orr,dis,disX,xvis⟩ := ht
    have sub : C ∪ E ⊆ V := by dsimp [C,E,V]; grind
    have eqV : C ∪ E = V ∩ K := by dsimp [C,E,V]; grind
    have sv : E ⊆ vertexFinset (C ∪ E) := fun p hp =>
      visible_in_child sub (mem_union_right _ hp) (xvis (mem_inter.mp hp).1)
    have hh := transfer_spec C E (disX.mono inter_subset_left inter_subset_left) sv
    obtain ⟨same,sep,extreme,density⟩ := hh
    obtain ⟨left',vl⟩ := il ol (K \ P)
    obtain ⟨right',vr⟩ := ir orr (K \ P)
    have eqC : (l.repair (K \ P)).stored ∪ (r.repair (K \ P)).stored = C \ P := by
      rw [left',right']; dsimp [C]; grind
    refine ⟨?_,vl,vr,?_,?_,?_,?_⟩
    · change _ ∪ (E ∪ P) = V ∩ K
      rw [eqC,same,eqV]
    · rw [left',right']
      exact dis.mono inter_subset_left inter_subset_left
    · change Disjoint (_ ∪ _) (E ∪ P)
      rwa [eqC]
    · change E ∪ P ⊆ vertexFinset ((_ ∪ _) ∪ (E ∪ P))
      rwa [eqC]
    · change 2*(vertexFinset ((_ ∪ _) ∪ (E ∪ P))).card ≤ (vertexFinset (_ ∪ _)).card+3*(E ∪ P).card
      rwa [eqC]

/-- Logical state of a single set between calls. Only the visible records
must be live. The child states of an arbitrary subtree can contain tombstones. -/
structure Rep where
  tree : Tree
  live : Finset Point
  valid : tree.Valid
  present : live ⊆ tree.stored
  visibleLive : vertexFinset tree.stored ⊆ live

theorem Rep.closure (s : Rep) : upperClosure s.live = upperClosure s.tree.stored :=
  closure_eq_of_vertices_live s.present s.visibleLive

def makeSet (p : Point) : Rep :=
  ⟨.leaf (some p),{p}, trivial,by simp [Tree.stored], fun q h => by
    simpa [Tree.stored] using upperVertices_subset _ (mem_vertexFinset.mp h)⟩

def join (a b : Rep) (hd : Disjoint a.tree.stored b.tree.stored) : Rep :=
  let root := Tree.join a.tree b.tree ∅
  let U := a.tree.stored ∪ b.tree.stored
  have owned : root.Owned := ⟨a.valid.owned,b.valid.owned,hd,disjoint_empty_right _,
    empty_subset _⟩
  have rebuilt := repair_correct root owned U
  have same : (root.repair U).stored = U := by simpa [root,U,Tree.stored] using rebuilt.1
  ⟨root.repair U,a.live ∪ b.live,rebuilt.2,by rw [same]; exact union_subset_union a.present b.present,
    by rw [same]; exact (vertices_union_subset ..).trans (union_subset_union a.visibleLive b.visibleLive)⟩

/-- Physical deletion purges the exposed dead vertices before normalizing
the extractor levels. Its ghost keep-set describes the final set of records. -/
def erase (s : Rep) (p : Point) : Rep :=
  let live := s.live.erase p
  let keep := purge s.tree.stored live
  have sub : live ⊆ s.tree.stored := (erase_subset ..).trans s.present
  have hp := purge_spec s.tree.stored live sub
  have hr := repair_correct s.tree s.valid.owned keep
  have he := hr.1.trans (inter_eq_right.mpr hp.2.1)
  ⟨s.tree.repair keep,live,hr.2,by rw [he]; exact hp.1,by rw [he]; exact hp.2.2⟩

theorem erase_hull (s : Rep) (p : Point) :
    upperClosure (erase s p).tree.stored = upperClosure (s.live.erase p) := (erase s p).closure.symm

theorem erase_space (s : Rep) (p : Point) :
    (erase s p).tree.entries ≤ 7 * s.tree.stored.card := by
  let K := purge s.tree.stored (s.live.erase p)
  have spec := repair_correct s.tree s.valid.owned K
  have hh := extractor_space _ (erase s p).valid
  have sub : (erase s p).tree.stored ⊆ s.tree.stored := spec.1 ▸ inter_subset_left
  have := card_le_card sub
  omega

end DCH.JoinDelete
