module
public import DCH.Unified.Merger.SpineFront.JumpMask
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open TaggedLane Crossing

def thin (mask : Masked) (v : Loc) (j : Fin 10) (w : Word) :=
  if mask v.node j then .nil else w

def Reduced (mask : Masked) (h g : Heap) (vs : List Loc) :=
  ∀ v ∈ vs, ∀ p q a b, h.lookup v.node = some (searchRow v p q a b) →
    g.lookup v.node = some (searchRow v p q (thin mask v 5 a) (thin mask v 6 b))

def NoJump (mask : Masked) (h : Heap) (vs : List Loc) (p : Loc) :=
  ∀ v ∈ vs, v.node ≠ p.node → ∀ row, h.lookup v.node = some row →
    thin mask v 5 (row 5) ≠ .ptr p.node ∧ thin mask v 6 (row 6) ≠ .ptr p.node

variable {mask : Masked} {h g : Heap} {vs l r : List Loc} {v : Loc} {w : Word}
  {j : PointerBridgeSearch.Links}

theorem thin_points (m : pointsTo vs w) (mask : Masked) (v : Loc) (j : Fin 10) :
    pointsTo vs (thin mask v j w) := by
  unfold thin;split
  · exact .inl rfl
  exact m

theorem reduced_tagged (path : Tagged h vs j) (reduce : Reduced mask h g vs) :
    ∃ u, Tagged g vs u := by
  apply TaggedLane.assemble path.nd
  intro l v r eq
  obtain ⟨a,b,left,right,rd⟩ := TaggedLane.read path eq
  exact ⟨_,_,thin_points left _ _ _,thin_points right _ _ _,reduce v (by simp [eq]) _ _ _ _ rd⟩

theorem reduced_segment (seg : Segment h l vs r) (reduce : Reduced mask h g vs) :
    Segment g l vs r := by
  intro a v b eq
  obtain ⟨_,_,left,right,rd⟩ := seg a v b eq
  exact ⟨_,_,thin_points left _ _ _,thin_points right _ _ _,reduce v (by simp [eq]) _ _ _ _ rd⟩

theorem reduced_node {k : Heap} {p q a b : Word}
    (bl : Blanked h k mask) (rd : h.lookup v.node = some (searchRow v p q a b))
    (same : g.lookup v.node = k.lookup v.node) (only : ∀ j, mask v.node j → j = 5 ∨ j = 6) :
    g.lookup v.node = some (searchRow v p q (thin mask v 5 a) (thin mask v 6 b)) := by
  obtain ⟨_,lk,fields⟩ := bl.read _ _ rd
  rw [same,lk];apply congrArg some;funext i
  have no (j : Fin 10) (l : j ≠ 5) (r : j ≠ 6) : ¬mask v.node j := fun e => (only _ e).elim l r
  fin_cases i <;> simp +decide (disch := decide) [fields,searchRow,thin,no]

theorem no_jump {x : Data} {p lo hi : Loc} {ws : ArchivePath.Port → Word}
    {root : ℕ} {tab : IncidentTable} {I : Inputs} {K : Finset Point} {u : Name} {b : Bool}
    (graph : Graph x root g) (logic : Logical x I K u) (mp : p ∈ x.all)
    (snap : Snapshot x lo p hi root ws) (chain : Tagged h (x.lane b) (x.jump b)) :
    NoJump (damageMask x p false tab ws) h (x.lane b) p := by
  intro v mv ne row rd
  have clear := snap.incoming tab graph logic mp mv ne chain rd
  constructor <;> unfold thin <;> split
  · simp
  · exact fun e => by exact (by assumption : ¬damageMask x p false tab ws v.node 5) (clear false e)
  · simp
  exact fun e => by exact (by assumption : ¬damageMask x p false tab ws v.node 6) (clear true e)

end DCH.Unified.Merger.SpineFront
