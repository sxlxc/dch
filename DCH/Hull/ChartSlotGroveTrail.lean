module

public import DCH.Hull.ChartSlotGroveLayer
import Mathlib.Tactic

/-! Decode both operand choices along the actual downlinks of a visible occurrence. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


def Layer.lines (v : Layer hs ranks d p H) :=
  v.leftBlock.lines ∪ v.rightBlock.lines

/-- Each successful descent from a joined block walks two occurrence
links, terminating in one allocated singleton. -/
inductive Trail (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) :
    Rows 9 → ℕ → Merger.Physical.Cell → ℕ → Finset Point → Prop
  | stop {H : Rows 9} {node : ℕ} {x : Merger.Physical.Cell}
      (base : Vertical H (d.base p) node x.addr 0) :
      Trail hs ranks d p H node x 0 {p}
  | more {H : Rows 9} {n : ℕ} (v : Layer hs ranks d p H)
      (tail : Trail hs ranks d p v.prior v.nodeOf v.z n v.chosen.lines) :
      Trail hs ranks d p H v.root v.x (n+1) v.lines

theorem Trail.path (trail : Trail hs ranks d p H node x n S) :
    Vertical H (d.base p) node x.addr (2*n) := by
  induction trail with
  | stop base => exact base
  | more v _ ih => rw [Nat.mul_succ];exact v.path ih

private theorem join_weight (hs : Merger.Spec op rep φ C) (l r : Block rep) :
    ((BlockState.primary hs).join l r).ret.weight=l.weight+r.weight :=
  (BlockState.primary hs).join_weight l r

theorem Family.positive (tree : Family hs ranks ∅ d H l node X) : 0<l.weight := by
  induction tree with
  | tip _ mem _ => rw [mem.unit];decide
  | branch _ size _ _ _ _ _ _ _ l r => rw [size];omega

theorem Family.trailBound (tree : Family hs ranks ∅ d H l node X) (hx : x∈X) (pt : x.point=p) :
    ∃n,Trail hs ranks d p H node x n l.lines ∧ n<l.weight := by
  induction tree generalizing x with
  | @tip heap leaf a A live mem _ =>
    obtain ⟨n,path⟩ := live.vertical x hx
    rw [live.hull.handles _ hx,pt] at path
    cases path with
    | leaf here top bot =>
      have hit : p∈UpperChain leaf.lines := live.hull.points ▸ List.mem_map.mpr ⟨_,hx,pt⟩
      have single := Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (upperVertices_subset _ (mem_upperChain.mp hit)))
        (by rw [Finset.card_singleton];exact mem.small)
      rw [←single]
      exact ⟨_,.stop (.leaf here top bot),by rw [mem.unit];decide⟩
    | push _ _ link _ _ => cases (mem.bottom x hx).symm.trans link
  | @branch old new left right a b U V u w v _ points size balanced fork lhs rhs dis live index ihl ihr =>
    obtain ⟨s,_,y,hy,py,link⟩ := (fork.high _ hx).1
    cases s with
    | true => cases hy
    | false =>
      change y∈fork.fork.lower at hy
      obtain ⟨side,_,z,hz,pz,down⟩ := (fork.low _ hy).1
      have yp := py.trans pt
      have zp := pz.trans yp
      let step : Layer hs ranks d p new := ⟨old,left,right,U,V,a,b,u,w,v,fork,lhs,rhs,dis,side,
        x,y,z,hx,hy,hz,pt,yp,zp,link,down,index,balanced⟩
      have child : ∃n,Trail hs ranks d p old step.nodeOf z n step.chosen.lines ∧ n<step.chosen.weight := by
        change ∃n,Trail hs ranks d p old (if side then b else a) z n (if side then right else left).lines ∧
          n<(if side then right else left).weight
        cases side
        · exact ihl hz zp
        · exact ihr hz zp
      obtain ⟨n,next,cost⟩ := child
      rw [points]
      refine ⟨_,.more step next,?_⟩
      rw [size]
      have lp := lhs.positive
      have rp := rhs.positive
      change n<(if side then right else left).weight at cost
      split at cost <;> omega

theorem Family.trail (tree : Family hs ranks ∅ d H l node X) (hx : x∈X) (pt : x.point=p) :
    ∃n,Trail hs ranks d p H node x n l.lines := by
  obtain ⟨n,tail,_⟩ := tree.trailBound hx pt
  exact ⟨n,tail⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
