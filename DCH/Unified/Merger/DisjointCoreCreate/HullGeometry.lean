module
public import DCH.Unified.Merger.DisjointCoreCreate.BackLinks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Filter
variable {I : Inputs} {xs ys : List Loc} {h : Heap}

theorem eval_unique (legal : I.Legal) (l : xs.map Loc.point = west I)
    (r : ys.map Loc.point = east I) :
    ∀ᶠ t in levels, ((xs ++ ys).map (Loc.eval t)).Nodup ∧
      (xs.map (Loc.eval t) = (painted t I ∅).left) ∧
      (ys.map (Loc.eval t) = (painted t I ∅).right) := by
  filter_upwards [TieBookWrapper.initial I,TieBookWrapper.padded legal ∅] with t eq pad
  have a : xs.map (Loc.eval t) = (painted t I ∅).left := by
    rw [show painted t I ∅ = evaluated t I from eq]
    exact (List.map_map ..).symm.trans (congrArg (List.map (TaggedPoint.eval t)) l)
  have b : ys.map (Loc.eval t) = (painted t I ∅).right := by
    rw [show painted t I ∅ = evaluated t I from eq]
    exact (List.map_map ..).symm.trans (congrArg (List.map (TaggedPoint.eval t)) r)
  refine ⟨?_,a,b⟩
  rw [List.map_append,a,b,List.nodup_append]
  have uniq (S : Finset Point) : (UpperChain S).Nodup :=
    (upperChain_increasing _).imp fun lt e => lt.ne (congrArg Prod.fst e)
  refine ⟨pad.legal.1 ▸ uniq _,pad.legal.2 ▸ uniq _,?_⟩
  rintro p mp q mq rfl
  exact Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr mp) (List.mem_toFinset.mpr mq)

theorem distinct (legal : I.Legal) (l : xs.map Loc.point = west I)
    (r : ys.map Loc.point = east I) :
    ∀ a ∈ xs ++ ys, ∀ b ∈ xs ++ ys, a.addr ≠ b.addr → cmp a.point b.point ≠ .eq := by
  obtain ⟨t,⟨nd,left,right⟩,pad,test⟩ := ((eval_unique legal l r).and
    ((TieBookWrapper.padded legal ∅).and (tests I.points))).exists
  have pool_ (v : Loc) (m : v ∈ xs ++ ys) : v.point ∈ activePool I.points := by
    apply pool (I:=I) (Finset.Subset.refl _)
    rw [← l,← r,← List.map_append]
    exact List.mem_map_of_mem m
  have points (v : Loc) (m : v ∈ xs ++ ys) : v.eval t ∈ (painted t I ∅).points := by
    have hit := List.mem_map_of_mem (f:=Loc.eval t) m
    rw [List.map_append,left,right] at hit
    simpa [Inputs.points] using hit
  intro a ma b mb ne e
  have z := test.x _ (pool_ a ma) _ (pool_ b mb)
  rw [e] at z
  have same := pad.general.columns (points a ma) (points b mb) (sub_eq_zero.mp z)
  exact ne (congrArg Loc.addr (List.inj_on_of_nodup_map nd ma mb same))

theorem valid (legal : I.Legal) (l : xs.map Loc.point = west I) (r : ys.map Loc.point = east I)
    (a : Stream h xs) (b : Stream h ys) (nd : (ids (xs++ys)).Nodup) :
    Sweep.Valid h (Merge.mix xs ys).reverse [] := by
  have perm : (Merge.mix xs ys).Perm (xs++ys) := List.merge_perm_append _
  have sub : (Merge.mix xs ys).reverse ++ [] ⊆ xs ++ ys := by
    intro v m
    apply perm.mem_iff.mp
    simpa using m
  refine ⟨?_,?_,fun _ ma _ mb => distinct legal l r _ (sub ma) _ (sub mb)⟩
  · intro v m
    exact (List.mem_append.mp (sub m)).elim (a.ready v) (b.ready v)
  rw [List.append_nil,ids,List.map_reverse,List.nodup_reverse]
  exact (perm.map Loc.addr).nodup_iff.mpr nd

theorem ordered (l : xs.map Loc.point = west I) (r : ys.map Loc.point = east I) :
    CertRefine.PerturbBridge.scan ((Merge.mix xs ys).map Loc.point) = hull I := by
  rw [hull,← l,← r]
  exact congrArg CertRefine.PerturbBridge.scan (List.map_merge (by intros;rfl))

end DCH.Unified.Merger.DisjointCoreCreate
