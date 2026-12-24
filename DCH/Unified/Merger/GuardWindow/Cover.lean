module

public import DCH.Unified.Merger.GuardWindow.Time
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Window
open MergerCharges
variable {d : Directory} {I : Inputs} {loc : LocatorTable} {side : Bool} {p : Point} {L : List Point}
    {old new : Finset Point} {x : Window d I loc side p L} {rs : List SearchResult}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)
local notation "S" => List.toFinset (Inputs.side I (!side))
local notation "V" => List.toFinset (Inputs.side I side)
local notation "T" => List.toFinset (Inputs.side J side)

/-- Charge a coordinate at most once across both chains and every
ticket. Repeated departures and those without a drop stay in the bill. -/
def residual (x : Window d I loc side p L) (rs : List SearchResult) (old new : Finset Point) :=
  let ds := Queue.departures x.batch.qs rs
  ds.length - (ds.toFinset ∩ (drops I J L old new false ∪ drops I J L old new true)).card

def baseCost (k f c : ℕ) := 2*k*(3*(3*f+1324)+6)+c
def perDrop (k : ℕ) := 2*k*5040+1

private theorem volume_bound {n l u x y d f k c hits z : ℕ}
    (base : 1+l ≤ n) (vol : u ≤ 3*(f*n)+960*l+364+840*hits)
    (left : x ≤ k*(3*u+6*n)) (right : y ≤ k*(3*u+6*n))
    (moves : d ≤ c*n+z) (both : hits ≤ 2*z) :
    x+y+d ≤ baseCost k f c*n+perDrop k*z := by
  have a := Nat.mul_le_mul_left (2*k) (show 3*u+6*n ≤ (3*(3*f+1324)+6)*n+5040*z by
    simp only [Nat.add_mul,Nat.mul_assoc];omega)
  rw [Nat.mul_add (2*k) _ (5040*z),← Nat.mul_assoc (2*k) _ n,← Nat.mul_assoc (2*k) 5040,
    Nat.mul_assoc 2 k (3*u+6*n)] at a
  rw [baseCost,perDrop,Nat.add_mul _ c n,Nat.add_mul _ 1 z,Nat.one_mul]
  omega

structure Match (x : Window d I loc side p L) (old new : Finset Point) (k f : ℕ) : Prop where
  archive : ∃ (a b : Finset Point) (u : MergerCharges.Publication) (limit energy fee : ℕ),
    Passes S V T a b limit u ∧
    limit ≤ energy + 7*directional S V a + directional V S b + fee ∧
    energy-u.energy+fee ≤ f*(N) ∧
    old = MergerCharges.project S V a b ∧ new = MergerCharges.project S T u.forward u.reverse ∧
    Tapes x.a.w u (N) k ∧ Tapes x.b.w u (N) k

theorem cover {k f c : ℕ} (legal : I.Legal) (edit : LegalReplace I side p L)
    (data : Match x old new k f) (small : x.residual rs old new ≤ c*(N)) :
    ∃ A B, Ledger.Charges I J L old new false A ∧ Ledger.Charges I J L old new true B ∧
      Disjoint A B ∧ BridgeCode.PreservesSelections I J old new ∧
      x.volume rs ≤ baseCost k f c*(N)+perDrop k*(A.card+B.card) := by
  obtain ⟨⟨a,b,u,limit,energy,fee,passes,entry,locality,prev,next,left,right⟩⟩ := data
  have vol := passes.volume legal edit entry prev next
  obtain ⟨A,B,l,r,sep,eq⟩ := disjoint_charges (I:=I) (K:=J) (L:=L) (old:=old) (new:=new)
  refine ⟨A,B,l,r,sep,by rw [prev,next];exact passes.preserves legal edit,?_⟩
  have cap := Nat.mul_le_mul_left 3 locality
  apply volume_bound (l:=L.length) (hits:=MergerCharges.count I J L old new)
    (by omega) (vol.trans (by omega)) left.size right.size
  · unfold residual at small
    dsimp only at small
    have le := Finset.card_le_card (show (Queue.departures x.batch.qs rs).toFinset ∩
      (drops I J L old new false ∪ drops I J L old new true) ⊆
      (drops I J L old new false ∪ drops I J L old new true) from Finset.inter_subset_right)
    omega
  have h := Finset.card_le_card (Finset.subset_union_left (s₁:=drops I J L old new false)
    (s₂:=drops I J L old new true))
  have i := Finset.card_le_card (Finset.subset_union_right (s₁:=drops I J L old new false)
    (s₂:=drops I J L old new true))
  unfold MergerCharges.count;omega

theorem amortized {k f c o fee trees reserve post : ℕ}
    (legal : I.Legal) (edit : LegalReplace I side p L) (data : Match x old new k f)
    (hits : List.Forall₂ Queue.Sound x.batch.qs rs) (events : x.batch.qs.length ≤ 2*L.length+12)
    (small : x.residual rs old new ≤ c*(N))
    (tree : TreeBill reserve post trees fee) (locality : x.retired+fee ≤ o*((N)+x.volume rs)) :
    let price := premium o (perDrop k)
    x.price rs + trees + priced price J new post ≤
      priced price I old reserve + linear o (baseCost k f c) (perDrop k)*(N) := by
  obtain ⟨_,_,left,right,_,keep,size⟩ := cover legal edit data small
  exact paid edit keep left right hits events size tree locality

end Window

end DCH.Unified.Merger.GuardWindow
