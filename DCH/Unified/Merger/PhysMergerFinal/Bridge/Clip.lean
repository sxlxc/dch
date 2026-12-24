module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Confined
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

open DisjointCoreBack LocalSearch
open MergerReplace.Search (model atAddr)
variable {A : Inputs} {g : Heap} {e : Point} {vs rest l r : List Loc}
  {F : Fence} {links : Links} {v : Loc} {y : Word}

theorem clip_left (tag : Tagged h (vs ++ rest) links) (sub : Contains h g)
    (last : before vs = .ptr F.l) (far : ∀ v ∈ vs, v.node ≠ F.r)
    (live : F.live g) (safe : Confined g vs) : ∃ j, Tagged (F.cut g) vs j := by
  have nd := tag.nd
  rw [List.map_append] at nd
  have ok := (List.nodup_append.mp nd).1
  apply assemble ok
  intro l v r eq
  have mv : v ∈ vs := by rw [eq];simp
  obtain ⟨a,c,ma,mc,rd⟩ := read tag (show vs ++ rest = l ++ v :: (r ++ rest) by
    rw [eq,List.append_assoc,List.cons_append])
  have lk := sub _ _ rd
  have bound : pointsTo vs c := safe _ mv _ lk true
  refine ⟨a,c,ma,drop_after tag.nd bound mc,?_⟩
  rw [eq] at last ok
  rw [Fence.cut,Finmap.lookup_insert_of_ne _ (far v mv)]
  let t : Endpoints := ⟨0,0,0,F.l⟩
  have adj := before_join (e:=t) ok last rest
  change (if v.node = F.l then _ else _) = _ at adj
  by_cases hit : v.node = F.l
  · have nil := before_join (e:=t) ok last []
    change (if v.node = F.l then _ else _) = _ at nil
    rw [ite_eq_left hit,List.append_nil] at nil
    rw [hit] at lk
    rw [hit,Finmap.lookup_insert,Option.some.inj (live.1.symm.trans lk),←nil]
    congr 1
    funext i;fin_cases i <;> rfl
  rw [Finmap.lookup_insert_of_ne _ hit,lk,← adj,ite_eq_right hit]

theorem clip_right (tag : Tagged h (rest ++ vs) links) (sub : Contains h g)
    (first : after vs = .ptr F.r) (far : ∀ v ∈ vs, v.node ≠ F.l)
    (live : F.live g) (safe : Confined g vs) : ∃ j, Tagged (F.cut g) vs j := by
  have nd := tag.nd
  rw [List.map_append] at nd
  have ok := (List.nodup_append.mp nd).2.1
  apply assemble ok
  intro l v r eq
  have mv : v ∈ vs := by rw [eq];simp
  obtain ⟨a,c,ma,mc,rd⟩ := read tag (show rest ++ vs = (rest ++ l) ++ v :: r by
    rw [eq,List.append_assoc])
  have lk := sub _ _ rd
  have bound : pointsTo vs a := safe _ mv _ lk false
  refine ⟨a,c,drop_before tag.nd bound ma,mc,?_⟩
  rw [eq] at first ok
  let t : Endpoints := ⟨0,0,F.r,0⟩
  have adj := after_join (e:=t) ok first rest
  change (if v.node = F.r then _ else _) = _ at adj
  by_cases hit : v.node = F.r
  · have nil := after_join (e:=t) ok first []
    change (if v.node = F.r then _ else _) = _ at nil
    rw [ite_eq_left hit,List.nil_append] at nil
    rw [hit] at lk
    rw [Fence.cut,hit,Finmap.lookup_insert,Option.some.inj (live.2.symm.trans lk),←nil]
    congr 1
    funext i;fin_cases i <;> rfl
  rw [F.free (far v mv) hit,lk,← adj,ite_eq_right hit]

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
