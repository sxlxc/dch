module

public import DCH.Unified.Merger.MergerReplace.Full
import Mathlib.Tactic

/-! Accounting and physical views at a published merger directory. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PerturbBridge
open FingerTree24SplitJoin (C_pot_join)
open Splitter (physSplitter firstPtr lastPtr)
open scoped Classical

def C := MergerReplace.C + 1

theorem hC : 0 < C := by unfold C; omega

theorem cap : MergerReplace.C ≤ C := by unfold C; omega

/-- The two totals follow the actual descriptor modes. A suspended tree
already includes its own reserve in the physical splitter contract. -/
inductive Partition (base : Rows 10) (band : ℕ) :
    Word → List Segment → ℕ → ℕ → Rows 10 → Prop
  | nil : Partition base band .nil [] 0 0 base
  | opened {i next z zs w xs p u v tree rest}
      (shape : Splitter.OpenShape w xs p tree)
      (data : Seed.Payloads base z.side z.points xs)
      (tail : Partition base band next zs u v rest)
      (dis : tree.Disjoint rest) (fresh : i ∉ tree ∪ rest) :
      Partition base band (.ptr i) (z::zs) (p+u) v ((tree ∪ rest).insert i
        (descriptor band next .nil w (firstPtr xs) (lastPtr xs) (.scalar xs.length)))
  | paused {i next z zs w xs c p u v tree rest}
      (shape : physSplitter.closed w (Splitter.values xs) c p tree)
      (data : Seed.Payloads base z.side z.points xs)
      (safe : Pointers tree (tree.keys ∪ base.keys))
      (tail : Partition base band next zs u v rest)
      (dis : tree.Disjoint rest) (fresh : i ∉ tree ∪ rest) :
      Partition base band (.ptr i) (z::zs) u (p+v) ((tree ∪ rest).insert i
        (descriptor band next (.scalar 1) w .nil .nil (.scalar xs.length)))

theorem partition_of_forest {base h : Rows 10} {band reserve : ℕ} {zs : List Segment}
    {w : Word} (forest : Forest base band w zs reserve h) :
    ∃ u v, Partition base band w zs u v h ∧ reserve = C_pot_join*u + v := by
  induction forest with
  | nil => exact ⟨0,0,.nil,by rw [Nat.mul_zero]⟩
  | cons handle _ dis fresh ih =>
    obtain ⟨u,v,part,rfl⟩ := ih
    cases handle with
    | opened shape data =>
      refine ⟨_,_,.opened shape data part dis fresh,?_⟩
      rw [Nat.mul_add, Nat.add_assoc]
      rfl
    | closed shape data safe =>
      exact ⟨_,_,.paused shape data safe part dis fresh,by omega⟩

def Bypasses (h : Rows 10) (xs : List TaggedPoint) :=
  ∃ addr, SymbolicBridgeSearch.SearchChainStored h addr (Search.model xs)
    (Search.bypass xs.length)

private theorem bypasses {g h : Rows 10} {xs : List TaggedPoint} {ads : List ℕ}
    (a : Search.Chain g xs ads) (inc : Seed.Contains g h) : Bypasses h xs := by
  obtain ⟨rows,prev,next,jump⟩ := a.stored
  refine ⟨Search.atAddr ads,?_,prev,next,jump⟩
  intro i hi
  obtain ⟨r,lk,rest⟩ := rows i hi
  exact ⟨r,inc _ _ lk,rest⟩

/-- All represented segments are accounted for, including empty segments.
The certificate credit is taken once, independently of the splitters. -/
def Accounts (d : Directory) (I : Inputs) (loc : LocatorTable) (phi : ℕ) (h : Rows 10) :=
  ∃ base band root zs u v g, CertifiedBands d band I loc base ∧
    Partition base band (.ptr root) zs u v g ∧ Seed.Contains g h ∧
    chain false zs = I.left ∧ chain true zs = I.right ∧
    mass zs ≤ 16*(1+I.left.length+I.right.length) ∧
    phi = (1+unitPrice)*credit I (selectedOrigins I) factor +
      (1+oracleCost)*(C_pot_join*u + v)

/-- Published state with the search views on the entire owned heap. -/
structure FullRep (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (owned : Rows 10) : Prop extends MergerRep d dir I loc phi owned where
  accounts : Accounts d I loc phi owned
  westStored : Bypasses owned (west I)
  eastStored : Bypasses owned (east I)

namespace FullRep
variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable} {h : Rows 10}

theorem ofMergerRep (a : MergerRep d dir I loc phi h) : FullRep d dir I loc phi h := by
  obtain ⟨root,g,l,r,xs,ys,idx,x,y,dr,dl,n,rfl⟩ := a.parts
  have inc : Seed.Contains (r ∪ (l ∪ g)) ((r ∪ (l ∪ g)).insert dir (header root xs ys)) :=
    fun i _ lk => (Finmap.lookup_insert_of_ne _ (fun (e : i = dir) =>
      n (e ▸ Finmap.mem_iff.mpr ⟨_,lk⟩))).trans lk
  obtain ⟨band,base,zs,p,_,bands,forest,left,right,sz,rfl,rfl⟩ := idx.parts
  obtain ⟨u,v,part,eq⟩ := partition_of_forest forest
  exact ⟨a,⟨base,band,root,zs,u,v,g,bands,part,
    fun _ _ lk => inc _ _ (under dr (under dl lk)),left,right,sz,by rw [eq];rfl⟩,
    bypasses x (fun _ _ lk => inc _ _ (under dr
      ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk))),
    bypasses y (fun _ _ lk => inc _ _
      ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk))⟩

variable (a : FullRep d dir I loc phi h)
include a

theorem valid_loc : loc.Valid I := a.toMergerRep.valid_loc

theorem live_space : h.keys.card ≤ C*(1+I.left.length+I.right.length) :=
  a.toMergerRep.live_space.trans (Nat.mul_le_mul_right _ cap)

theorem base_disjoint :
    (∀ p ∈ I.points, d.base p ∉ h.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) :=
  a.toMergerRep.base_disjoint

theorem locator_base : ∀ p ∈ I.visible, ∃ r, h.lookup (loc.locate p) = some r ∧
    r 0 = .ptr (d.base p) := a.toMergerRep.locator_base

theorem closed_ptrs : ∀ i r, h.lookup i = some r → ∀ f : Fin 10, ∀ j, r f = .ptr j →
    j ∈ h.keys ∨ ∃ q ∈ I.points, j = d.base q := a.toMergerRep.closed_ptrs

theorem rep_congr_dir (same : ∀ q ∈ I.points, d'.base q = d.base q) :
    FullRep d' dir I loc phi h := ofMergerRep (a.toMergerRep.rep_congr_dir same)

end FullRep
end DCH.Unified.Merger.MergerReplaceCycle
