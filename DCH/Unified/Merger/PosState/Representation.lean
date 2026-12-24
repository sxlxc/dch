module

public import DCH.Unified.Merger.PosState.Fast
public import DCH.Unified.Merger.PosState.Width
public import DCH.Unified.Merger.PosState.Header
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

open SiteWorklistFast (FastSite fastReserve rate)

def C_conv := (allowance ((C+128)*(C+2)+2048)).val
def fastRate := (allowance (rate * (treeRate * 2))).val
def C_inner := MergerInit.C_init + C + fastRate + C_conv + 256
theorem hC_inner : 0 < C_inner := by unfold C_inner;omega

def volume (I : Inputs) := 1 + I.left.length + I.right.length

def posPhi (credit : ℕ) (x y : FastSite) := credit + rate * fastReserve [x,y]

structure Inventory (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (owned : Rows 10) (root credit : ℕ) (h g : Rows 10)
    (xs ys : List Site) (x y : FastSite) : Prop where
  view : View d root I loc credit h xs ys
  trees : ∃ raw, DirectLinks.Overlay raw h (xs ++ ys) ∧
    Archive raw I false xs x ∧ Archive raw I true ys y
  reverse : Reverse.Change true (xs ++ ys) h g
  fresh : dir ∉ g
  eq : owned = g.insert dir (headerRow root xs ys)
  deposit : phi = posPhi credit x y + C_conv * volume I

structure Inner (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (owned : Rows 10) : Prop where
  pos_width : PosWidth I
  parts : ∃ root credit h g xs ys x y, Inventory d dir I loc phi owned root credit h g xs ys x y
  away : ∀ p ∈ I.points, d.base p ∉ owned.keys

variable {d d' : Directory} {dir root phi credit : ℕ} {I : Inputs} {loc : LocatorTable}
    {owned h g : Rows 10} {xs ys : List Site} {x y : FastSite}

theorem Inventory.price (a : Inventory d dir I loc phi owned root credit h g xs ys x y) :
    phi ≤ credit + fastRate * volume I + C_conv * volume I := by
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,_,_,l⟩,_,_,_,_,_,_,_,_,_,r⟩ := a.trees
  apply le_trans _ (Nat.add_le_add (Nat.add_le_add (le_refl credit)
    (Nat.mul_le_mul_right (volume I) (allowance (rate * (treeRate*2))).property))
      (le_refl (C_conv * volume I)))
  rw [a.deposit,posPhi,Nat.mul_assoc rate, Nat.mul_assoc treeRate]
  refine Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left rate ?_)) le_rfl
  simp only [fastReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,SiteWorklistFast.fastPhi]
  apply (Nat.add_le_add l r).trans
  rw [← Nat.mul_add,a.view.count.1,a.view.count.2]
  apply Nat.mul_le_mul_left
  unfold volume;omega

theorem Inventory.card (a : Inventory d dir I loc phi owned root credit h g xs ys x y) :
    owned.keys.card = h.keys.card+1 := by
  rw [a.eq,keys_insert_card_of_notMem _ (fun m => a.fresh (Finmap.mem_keys.mp m)),a.reverse.keys]

theorem Inner.ofRepaired (w : PosWidth I)
    (a : Inventory d dir I loc phi owned root credit h g xs ys x y)
    (free : ∀ p ∈ I.points, d.base p ≠ dir) : Inner d dir I loc phi owned := by
  refine ⟨w,⟨_,_,_,_,_,_,_,_,a⟩,?_⟩
  intro p m
  rw [a.eq,keys_insert_eq,a.reverse.keys,Finset.mem_insert]
  exact not_or.mpr ⟨free p m,a.view.direct.base_disjoint.1 p m⟩

theorem conversion_delta {side : Bool} {p : Point} {L : List Point}
    (e : LegalReplace I side p L) :
    C_conv * volume (I.replace side p L) + C_conv =
      C_conv * volume I + C_conv * L.length := by
  have size := SmallSideMerger.size_after e
  dsimp only at size
  rw [← Nat.mul_succ,← Nat.mul_add]
  congr 1
  unfold volume; omega

end DCH.Unified.Merger.PosState
