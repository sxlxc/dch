module

public import DCH.Hull.ChartSlotGroveIndexTracked
public import DCH.Hull.ChartSlotGrovePortalEntry
import Mathlib.Tactic

/-! Read the chosen subtree at each descent and retain its original primary block and weight. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

inductive Weighed (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) :
    Rows 9 → ℕ → Vertex → ℕ → Block rep → Prop
  | stop {H : Rows 9} {node : ℕ} {x : Vertex} {out : Block rep}
      (base : Vertical H (d.base p) node x.addr 0)
      (points : out.lines={p}) (unit : out.weight=1) :
      Weighed hs ranks d p H node x 0 out
  | more {H : Rows 9} {n : ℕ} {out : Block rep} (v : Layer hs ranks d p H)
      (pts : out.lines=v.lines) (size : out.weight=v.leftBlock.weight+v.rightBlock.weight)
      (tail : Weighed hs ranks d p v.prior v.nodeOf v.z n v.chosen) :
      Weighed hs ranks d p H v.root v.x (n+1) out

/-- Each pair was built from blocks of equal original weight.  Deleting a line
does not change that weight, even when one child has no live lines left. -/
theorem Weighed.weight (go : Weighed hs ranks d p H node x n out) :
    out.weight=2^n := by
  induction go with
  | stop _ _ size => simpa using size
  | more v _ size _ ih =>
    have l : v.chosen.weight=v.leftBlock.weight := by
      unfold Layer.chosen
      split
      · exact v.balanced.symm
      · rfl
    rw [size,←v.balanced,←l,ih,pow_succ]
    omega

theorem Weighed.trail (go : Weighed hs ranks d p H node x n out) :
    Trail hs ranks d p H node x n out.lines := by
  induction go with
  | stop base pts _ => rw [pts];exact .stop base
  | more v pts _ _ ih => rw [pts];exact .more v ih

theorem weighed (tree : Family hs ranks ∅ d H l node X) (hx : x∈X) (pt : x.point=p) :
    ∃n,Weighed hs ranks d p H node x n l ∧ n<l.weight := by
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
      exact ⟨_,.stop (.leaf here top bot) single.symm mem.unit,by rw [mem.unit];decide⟩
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
      have child : ∃n,Weighed hs ranks d p old step.nodeOf z n step.chosen ∧ n<step.chosen.weight := by
        change ∃n,Weighed hs ranks d p old (if side then b else a) z n (if side then right else left) ∧
          n<(if side then right else left).weight
        cases side
        · exact ihl hz zp
        · exact ihr hz zp
      obtain ⟨n,next,cost⟩ := child
      refine ⟨_,.more step points size next,?_⟩
      rw [size]
      have lp := lhs.positive
      have rp := rhs.positive
      change n<(if side then right else left).weight at cost
      split at cost <;> omega


theorem weigh (tree : Family hs ranks ∅ d H l node X) (hx : x∈X) (pt : x.point=p)
    (path : Trail hs ranks d p H node x n S) : Weighed hs ranks d p H node x n l := by
  obtain ⟨a,way,_⟩ := weighed tree hx pt
  have eq := path.path.unique way.trail.path
  exact (show a=n by omega) ▸ way

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
