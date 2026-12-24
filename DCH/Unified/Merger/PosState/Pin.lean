module

public import DCH.Unified.Merger.PosState.Fingers
public import DCH.Unified.Merger.PosState.Structural
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Trees
open FingerTree24Mut (Item)
open SiteWorklistFast (FastSite Owns)
open Splitter (OpenShape firstPtr lastPtr)
variable {d : Directory} {dir root phi k : ℕ} {I : Inputs} {loc : LocatorTable}
    {owned h g raw : Rows 10} {xs ys zs : List Site} {x y z : FastSite} {b : Bool}

def Pin (owned : Rows 10) (dir : ℕ) (b : Bool) (n : ℕ) (z : FastSite) :=
  ∃ a row r w items q tree, owned.lookup dir = some row ∧ row (if b then 2 else 1) = .ptr a ∧
    owned.lookup a = some r ∧ r 6 = firstPtr items ∧ items.length = n ∧ items ≠ [] ∧
    Seed.Contains tree owned ∧ Owns z tree ∧ OpenShape w items q tree ∧ z = openSite b w items q

theorem pin (a : Inventory d dir I loc phi owned root k h g xs ys x y)
    (o : DirectLinks.Overlay raw h (xs++ys)) (ar : Archive raw I b zs z)
    (side : zs = if b then ys else xs) (width : PosWidth I) :
    Pin owned dir b (I.side b).length z := by
  obtain ⟨w,is,q,t,inc,⟨own,sh⟩,data,eq,rfl,_⟩ := ar
  have len : is.length = (I.side b).length := List.Forall₂.length_eq data
  have size : 2 ≤ is.length := len.symm ▸ (by cases b;exact width.1;exact width.2 : 2 ≤ (I.side b).length)
  have mem : Seed.Contains t owned := by
    have sg := contains a.view o a.reverse sh inc
    intro i v l
    have hit := sg _ _ l
    have ne : i ≠ dir := fun e => a.fresh (e ▸ Finmap.mem_of_lookup_eq_some hit)
    rw [a.eq,Finmap.lookup_insert_of_ne _ ne,hit]
  have sl : zs ⊆ xs++ys := by rw [side];cases b <;> simp
  have lk : ∀ c ∈ zs, fieldAt h c.addr 6 = .ptr c.leaf := by
    rw [side];cases b
    · exact fun _ m => (a.view.left.2 _ m).2.2.1
    exact fun _ m => (a.view.right.2 _ m).2.2.1
  have hd : headerRow root xs ys (if b then 2 else 1) = front zs := by
    rw [side];cases b <;> rfl
  cases zs with
  | nil => simp at eq;subst is;contradiction
  | cons c cs =>
    have hit := sl (List.mem_cons_self (a:=c) (l:=cs))
    obtain ⟨r,l⟩ := Finmap.mem_iff.mp (a.view.live c hit)
    have rd := (a.view.unchanged a.reverse c hit).trans l
    have ne : c.addr ≠ dir := fun e => a.fresh (e ▸ Finmap.mem_of_lookup_eq_some rd)
    have leaf := lk c List.mem_cons_self
    rw [at_read l] at leaf
    have first : firstPtr is = .ptr c.leaf := by
      rw [firstPtr,← List.head?_map,eq];rfl
    exact ⟨c.addr,_,r,w,is,q,t,by rw [a.eq,Finmap.lookup_insert],hd,
      by rw [a.eq,Finmap.lookup_insert_of_ne _ ne,rd],leaf.trans first.symm,len,
      fun e => by simp [e] at size,mem,own,sh,rfl⟩

end Trees

end DCH.Unified.Merger.PosState
