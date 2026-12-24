module
public import DCH.Unified.Merger.DisjointCoreCreate.CellBank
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

open SymbolicCreate Archive ArchiveSpace Anchors Set
namespace Cell

def weight (S : Finset Point) (t : Params) (g : SymGap) :=
  columns S (g.lo.evalX t) (g.hi.evalX t) + 3
def mass (S : Finset Point) (t : Params) (gs : List SymGap) := (gs.map (weight S t)).sum
def credit (n k : ℕ) := 28*n+(treeRate+432)*k

variable {x : Data} {I J : Inputs} {t : Params} {d : Bool} {S : Finset Point}
  {xs ys : List Loc} {gs : List SymGap} {g : SymGap}

theorem length (S : Finset Point) (l r : ℝ) :
    (closedPart (UpperChain S) l r).length ≤ columns S l r + 2 := by
  have nd : (UpperChain S).Nodup :=
    (upperChain_increasing S).imp (fun a eq => a.ne (congrArg Prod.fst eq))
  rw [closedPart,← List.countP_eq_length_filter]
  apply (closed_open_columns _ (upperChain_increasing S) _ _).trans
  apply Nat.add_le_add_right
  rw [openColumns,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (nd.filter _)]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨m,h⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
  exact Finset.mem_filter.mpr ⟨upperVertices_subset _ (mem_upperChain.mp m),
    Ioo_subset_Ioc_self (of_decide_eq_true h)⟩

theorem total (p : Placed xs ys t gs) (S : Finset Point) :
    mass S t gs ≤ S.card + 3*gs.length := by
  suffices ∀ n ≤ S.card, (∀ g ∈ gs, n ≤ beforeCount S (g.lo.evalX t)) →
      mass S t gs+n ≤ S.card+3*gs.length from by simpa using this 0 (Nat.zero_le _) (by simp)
  induction gs with
  | nil => simp [mass]
  | cons g gs ih =>
    intro n cap lower_
    have first := lower_ g List.mem_cons_self
    have eq := column_count S (show g.lo.evalX t ≤ g.hi.evalX t from (p.width g List.mem_cons_self).le)
    obtain ⟨ord,tail⟩ := List.pairwise_cons.mp p.order
    have next_ := ih ⟨fun _ h => p.width _ (.tail _ h),tail,fun _ h => p.ends _ (.tail _ h)⟩
      (beforeCount S (g.hi.evalX t)) (Finset.card_filter_le ..)
      (fun z m => before_mono S (ord z m))
    rw [mass,List.map_cons,List.sum_cons,weight,List.length_cons]
    unfold mass at next_
    omega

theorem mass_snoc (S : Finset Point) (t : Params) (gs : List SymGap) (g : SymGap) :
    mass S t (gs++[g]) = mass S t gs + weight S t g := by simp [mass]

theorem pay (m n l a b : ℕ) (le : m ≤ n) (len : 1+l ≤ a) :
    work (n-m) l + 4 + credit m b ≤ credit n (b+a) := by
  suffices ∀ r : ℕ, 28*(n-m)+(r+78)*(1+l)+350+4+(28*m+(r+432)*b) ≤
      28*n+(r+432)*(b+a) from this treeRate
  intro r
  have h := Nat.mul_le_mul_left (r+432) len
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at h ⊢
  omega

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
