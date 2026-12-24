module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Geometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Filter MergerBands
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)

open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {h : Heap} {i j : ℕ} {d : Bool} {τ : PerturbCmp.Params}
open Set
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {x : Data}
def Protected (x : Data) (τ : Params) (A : Inputs) :=
  ∀ (e : Point), e ∈ A.equalities → ∀ (d : Bool) (i j : ℕ) (dir : Bool)
    (hi : i < (x.lane d).length) (hj : j < (x.lane d).length),
    x.jump d i dir = some j →
    e.1 ∉ Ioo (min ((x.lane d)[i].eval τ).1 ((x.lane d)[j].eval τ).1)
      (max ((x.lane d)[i].eval τ).1 ((x.lane d)[j].eval τ).1)


open DisjointCoreBack LocalSearch
open MergerReplace.Search (model atAddr)
variable {A : Inputs} {g : Heap} {e : Point} {vs rest l r : List Loc}
  {F : Fence} {links : Links} {v : Loc} {y : Word}

def Confined (g : Heap) (vs : List Loc) :=
  ∀ v ∈ vs, ∀ row, g.lookup v.node = some row →
    ∀ dir, pointsTo vs (row (bypassField dir))

theorem confined (safe : Protected x τ A) (hit : e ∈ A.equalities)
    (tag : Tagged h (x.lane d) (x.jump d)) (sub : Contains h g) (part : vs ⊆ x.lane d)
    (gap : ∀ v ∈ vs, ∀ u ∈ x.lane d, u ∉ vs →
      e.1 ∈ Ioo (min (v.eval τ).1 (u.eval τ).1) (max (v.eval τ).1 (u.eval τ).1)) :
    Confined g vs := by
  intro v mv row lk dir
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (part mv)
  have lt : i < (model ((x.lane d).map Loc.point)).length := by simpa [model] using hi
  have rd := tag.nodeRow i lt
  rw [at_node hi] at rd
  rw [Option.some.inj (lk.symm.trans (sub _ _ rd))]
  suffices pointsTo vs (linkWord (atAddr ((x.lane d).map Loc.node)) (x.jump d i dir)) by
    cases dir <;> exact this
  cases eq : x.jump d i dir with
  | none => exact .inl rfl
  | some j =>
    have hj : j < (x.lane d).length := by
      simpa [model] using (tag.directed i lt dir j eq).1
    refine .inr ⟨(x.lane d)[j],?_,by rw [linkWord,at_node hj]⟩
    by_contra off
    exact safe e hit d i j dir hi hj eq (gap _ mv _ (List.getElem_mem hj) off)

theorem drop_after (nd : ((vs ++ rest).map Loc.node).Nodup)
    (a : pointsTo vs y) (b : pointsTo (r ++ rest) y) : pointsTo r y := by
  rcases a with nil|⟨u,m,rfl⟩
  · exact .inl nil
  rcases b with h|⟨z,n,e⟩
  · exact .inl h
  exact .inr ⟨z,(List.mem_append.mp n).resolve_right (fun off =>
    distinct_sides nd m off (Word.ptr.inj e)),e⟩

theorem drop_before (nd : ((rest ++ vs).map Loc.node).Nodup)
    (a : pointsTo vs y) (b : pointsTo (rest ++ l) y) : pointsTo l y := by
  rcases a with nil|⟨u,m,rfl⟩
  · exact .inl nil
  rcases b with h|⟨z,n,e⟩
  · exact .inl h
  exact .inr ⟨z,(List.mem_append.mp n).resolve_left (fun off =>
    distinct_sides nd off m (Word.ptr.inj e).symm),e⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
