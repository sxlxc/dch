module

public import DCH.Hull.ChartSlotPeelShelterForest
public import DCH.Hull.ChartSlotGroveIndexWeighed
public import DCH.Hull.ChartSlotGrovePortalEntry
import Mathlib.Tactic

/-! A weighted path equipped with the mode of each nonterminal layer. -/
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


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}
def OtherInstalled (v : Layer hs ranks d p H) (J : Rows 9) (fee : ℕ) :=
  InstalledTree hs ranks d J v.other (if v.side then v.leftNode else v.rightNode)
    (pair v.leftCells v.rightCells (!v.side)) fee

inductive PrimedPath (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) :
    Rows 9 → ℕ → Vertex → ℕ → Block rep → ℕ → Prop
  | stop {funds : ℕ} {H : Rows 9} {node : ℕ} {x : Vertex} {out : Block rep}
      (base : Vertical H (d.base p) node x.addr 0)
      (points : out.lines={p}) (unit : out.weight=1) :
      PrimedPath hs ranks d p H node x 0 out funds
  | more {funds chosen extra reserve : ℕ} {H : Rows 9} {n : ℕ} {out : Block rep} (v : Layer hs ranks d p H)
      (pts : out.lines=v.lines) (size : out.weight=v.leftBlock.weight+v.rightBlock.weight)
      (other : OtherInstalled v v.prior extra)
      (mode : 0<n → InstalledPair v.pair)
      (due : 0<n → pendingCredit v.pair≤reserve)
      (supply : chosen+extra+7000*credit v.lines+7*reserve≤funds)
      (tail : PrimedPath hs ranks d p v.prior v.nodeOf v.z n v.chosen chosen) :
      PrimedPath hs ranks d p H v.root v.x (n+1) out funds


theorem PrimedPath.weighed (go : PrimedPath hs ranks d p H node x n out funds) :
    Weighed hs ranks d p H node x n out := by
  induction go with
  | stop base pts unit => exact .stop base pts unit
  | more v pts size _ _ _ _ _ ih => exact .more v pts size ih

theorem PrimedPath.trail (go : PrimedPath hs ranks d p H node x n out funds) :
    Trail hs ranks d p H node x n out.lines := go.weighed.trail

theorem InstalledTree.path (tree : InstalledTree hs ranks d H l node X funds) (hx : x∈X) (pt : x.point=p) :
    ∃n,PrimedPath hs ranks d p H node x n l funds ∧ n<l.weight := by
  induction tree generalizing x with
  | @tip _ heap leaf a A live mem =>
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
  | @branch funds a₁ a₂ reserve old new left right a b U V u w v _ points size balanced fork lhs rhs dis live index mode supply ihl ihr =>
    obtain ⟨s,_,y,hy,py,link⟩ := (fork.high _ hx).1
    cases s with
    | true => cases hy
    | false =>
      change y∈fork.fork.lower at hy
      obtain ⟨side,_,z,hz,pz,down⟩ := (fork.low _ hy).1
      have yp := py.trans pt
      have zp := pz.trans yp
      let step : Layer hs ranks d p new := ⟨old,left,right,U,V,a,b,u,w,v,fork,lhs.family,rhs.family,dis,side,
        x,y,z,hx,hy,hz,pt,yp,zp,link,down,index,balanced⟩
      have child : ∃n,PrimedPath hs ranks d p old step.nodeOf z n step.chosen (if side then a₂ else a₁) ∧ n<step.chosen.weight := by
        change ∃n,PrimedPath hs ranks d p old (if side then b else a) z n (if side then right else left) (if side then a₂ else a₁) ∧
          n<(if side then right else left).weight
        cases side
        · exact ihl hz zp
        · exact ihr hz zp
      obtain ⟨n,next,cost⟩ := child
      have lp := lhs.family.positive
      have rp := rhs.family.positive
      change n<(if side then right else left).weight at cost
      refine ⟨_,.more (extra:=if side then a₁ else a₂) (reserve:=reserve) step points size ?_ ?_ ?_ ?_ next,?_⟩
      · change InstalledTree hs ranks d old (if side then left else right)
          (if side then a else b) (pair U V (!side)) (if side then a₁ else a₂)
        cases side
        · exact rhs
        exact lhs
      · intro positive
        exact ⟨index,(mode (by split at cost <;> omega)).current⟩
      · intro positive
        exact (mode (by split at cost <;> omega)).bound
      · change _+_+7000*credit (left.lines∪right.lines)+7*reserve≤funds
        split <;> omega
      · rw [size]
        split at cost <;> omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
