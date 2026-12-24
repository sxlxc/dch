module

public import DCH.JoinDelete.Credit
import Mathlib.Tactic

/-! The clean deletion case of the depth potential in §3.2. A visited block
pays for entering that level and for precisely its ordered reply. Ancestors
whose replies have yet to be propagated retain that part of the credit. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.ReplyPath
open scoped Classical

variable {S T : Finset Point} {p : Point} {xs : List (Finset Point)}

def reply (S : Finset Point) (p : Point) := newlyVisible S (S.erase p)

theorem source {q : Point} (hit : q∈reply S p) :
    q∈S ∧ q≠p ∧ q∉UpperChain S := by
  obtain ⟨mem,neq⟩ := List.mem_filter.mp hit
  have src := Finset.mem_erase.mp (upperVertices_subset _ (mem_upperChain.mp mem))
  exact ⟨src.2,src.1,of_decide_eq_true neq⟩

theorem deletion (S : Finset Point) (p : Point) :
    Removal (fun _ => true) S (S.erase p) p :=
  ⟨Finset.erase_subset _ _,Finset.notMem_erase _ _,fun _ h ne _ => Finset.mem_erase.mpr ⟨ne,h⟩⟩

theorem reply_size (hit : p∈UpperChain S) : (reply S p).length+1≤S.card := by
  have nd : (reply S p).Nodup :=
    ((upperChain_increasing (S.erase p)).imp fun h e => h.ne (congrArg Prod.fst e)).filter _
  have sub : (reply S p).toFinset⊆S.erase p := by
    intro q mem
    obtain ⟨inside,ne,_⟩ := source (List.mem_toFinset.mp mem)
    exact Finset.mem_erase.mpr ⟨ne,inside⟩
  rw [←List.toFinset_card_of_nodup nd]
  exact (Nat.add_le_add_right (Finset.card_le_card sub) 1).trans_eq
    (Finset.card_erase_add_one (upperVertices_subset _ (mem_upperChain.mp hit)))

def credit (S : Finset Point) := (levelCredit (fun _ => true) S).toNat

theorem release (hit : p∈UpperChain S) :
    credit (S.erase p)+4*((reply S p).length+1)=credit S := by
  have before := levelCredit_nonneg (fun _ => true) S
  have after := levelCredit_nonneg (fun _ => true) (S.erase p)
  have cost := levelCredit_remove (deletion S p) hit
  change _+4*liveCount _ (reply S p)+4=_+4*deadCount _ (reply S p) at cost
  simp [liveCount,deadCount] at cost
  unfold credit
  omega

theorem upper (S : Finset Point) : credit S ≤ 8*S.card := by
  simp [credit,levelCredit,liveCount,deadCount]

/-- The list consists of the suspended ancestors in root-to-leaf order.
The last argument is the pair at which the physical deletion starts. -/
inductive Pending (p : Point) : List (Finset Point) → Finset Point → Finset Point → Prop
  | bottom {S : Finset Point} (hit : p∈UpperChain S) : Pending p [] S S
  | caller {S : Finset Point} {xs : List (Finset Point)} {T U : Finset Point} (hit : p∈UpperChain S) (sub : U⊆S)
      (tail : Pending p xs U T) : Pending p (S::xs) S T

def volume (p : Point) (xs : List (Finset Point)) :=
  (xs.map (fun U => (reply U p).length+1)).sum

def balance (xs : List (Finset Point)) := (xs.map credit).sum

def remaining (p : Point) (xs : List (Finset Point)) :=
  balance (xs.map fun U => U.erase p)

theorem Pending.charges (path : Pending p xs S T) :
    p∈UpperChain T ∧ T⊆S ∧ xs.length≤volume p xs ∧
    remaining p xs+4*volume p xs=balance xs := by
  induction path with
  | bottom hit => exact ⟨hit,Finset.Subset.refl _,le_rfl,rfl⟩
  | @caller S xs T U hit sub _ ih =>
    obtain ⟨tail,small,len,eq⟩ := ih
    refine ⟨tail,small.trans sub,?_,?_⟩
    · change xs.length+1≤(reply S p).length+1+volume p xs
      omega
    · change credit (S.erase p)+remaining p xs+4*((reply S p).length+1+volume p xs)=
        credit S+balance xs
      have := release hit
      omega

end DCH.JoinDelete.ReplyPath
