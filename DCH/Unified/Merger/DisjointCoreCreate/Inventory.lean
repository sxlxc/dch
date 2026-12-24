module
public import DCH.Unified.Merger.DisjointCoreCreate.Wire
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

open TaggedBridgeSearch
open MergerReplace.Search (atAddr model)
open DCH.JoinDelete.Physical (Directory)
variable {h g : Heap} {d : Directory} {b : Bool} {w : Word} {xs : List Loc}

def inv (xs : List Loc) := ids xs ++ xs.map Loc.cache

structure Inventory (h : Heap) (ns : List ℕ) : Prop where
  keys : h.keys = ns.toFinset
  count : h.keys.card = ns.length

theorem Inventory.simple {ns} (p : Inventory h ns) : ns.Nodup :=
  (Multiset.toFinset_card_eq_card_iff_nodup (m:=(ns : Multiset ℕ))).mp
    (p.keys ▸ p.count : ns.toFinset.card = ns.length)

theorem Inventory.join {ns ms} (a : Inventory h ns) (c : Inventory g ms)
    (sep : h.Disjoint g) : Inventory (h ∪ g) (ns++ms) :=
  ⟨by rw [Finmap.keys_union,a.keys,c.keys,List.toFinset_append],
    by rw [rows_union_card sep,a.count,c.count,List.length_append]⟩

theorem Inventory.same {ns} (a : Inventory h ns) (keys : g.keys = h.keys) :
    Inventory g ns := ⟨keys.trans a.keys,by rw [keys,a.count]⟩

theorem back_inv (a : Back d b h w xs) : Inventory h (inv xs) := by
  induction a with
  | nil => constructor <;> simp [inv,ids]
  | @add h w v vs _ fr fresh _ _ _ ih =>
    constructor
    · rw [keys_insert_eq,keys_insert_eq,ih.keys]
      simp [inv,ids]
    rw [keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m)),
      keys_insert_card_of_notMem _ (fun m => fr (Finmap.mem_keys.mp m)),ih.count]
    simp [inv,ids];omega

theorem back_rev (a : Back d b h w xs.reverse) : Inventory h (inv xs) := by
  obtain ⟨keys,count⟩ := back_inv a
  constructor
  · simpa [inv,ids] using keys
  simpa [inv,ids] using count

private theorem equalKeys {a b : ℕ → ℕ} {t u : ℕ → Word} {A B : SymChain}
    (x : PtrChainTagged h a t A) (y : PtrChainTagged h b u B)
    (same : cursor a A.length 0 = cursor b B.length 0) :
    chainKeys a A.length = chainKeys b B.length := by
  have eq (i : ℕ) (m : i ≤ A.length) (n : i ≤ B.length) :
      cursor a A.length i = cursor b B.length i := by
    induction i with
    | zero => exact same
    | succ i ih =>
      have e := ih (by omega) (by omega)
      rw [cursor,cursor,ite_eq_right (by omega),ite_eq_right (by omega)] at e
      have r := x.nodeRow i m
      rw [Word.ptr.inj e] at r
      exact congrFun (Option.some.inj (r.symm.trans (y.nodeRow i n))) 4
  have len : A.length = B.length := by
    have z := eq (min A.length B.length) (min_le_left ..) (min_le_right ..)
    rcases lt_trichotomy A.length B.length with p|p|p
    · simp [min_eq_left p.le,cursor,p.ne] at z
    · exact p
    simp [min_eq_right p.le,cursor,p.ne] at z
  rw [chainKeys,chainKeys,← len]
  refine Finset.image_congr fun i hi => ?_
  have m := Finset.mem_range.mp hi
  have e := eq i m.le (by omega)
  simpa [cursor,m.ne,show i ≠ B.length by omega] using e

theorem search_inv {ns : List ℕ} {tag : ℕ → Word} {ps : List TaggedPoint}
    (own : search.owns (front ns) g) (sub : SymbolicCreate.HeapSub g h)
    (tree : PtrChainTagged h (atAddr ns) tag ⟨model ps,fun _ _ => none⟩)
    (len : ns.length = ps.length) (nd : ns.Nodup) : Inventory g ns := by
  obtain ⟨a,t,A,x,keys,head⟩ := own
  have lift_ : PtrChainTagged h a t A := ⟨x.toLayout,fun _ m => sub _ _ (x.nodeRow _ m)⟩
  have top : front ns = cursor (atAddr ns) (model ps).length 0 := by
    rw [model];simp only [← len];cases ns <;> rfl
  have e := equalKeys lift_ tree (head.symm.trans top)
  rw [SymChain.length,model,← len,chainKeys_list] at e
  exact ⟨keys.trans e,by rw [keys,e,List.toFinset_card_of_nodup nd]⟩

end DCH.Unified.Merger.DisjointCoreCreate
