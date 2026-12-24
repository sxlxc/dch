module

public import DCH.IntervalTree.EpochSplitPrice
public import DCH.IntervalTree.PublicationCost
import Mathlib.Tactic

/-! A clock for the interleaved lifetime of the physical endpoint tree.
Ordinary searches and collateral split work telescope across arbitrary
catalog changes; only endpoint insertions advance this clock. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree Parametric Kinetic BucketMemory Cslib.Algorithms.Lean
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

def clock (hp : VerticalHeap H D) (j : ℕ) (xs : List ℝ) :=
  (Addressed.run (degree j) xs).time+xs.length*(70*j)+
    unitsHistory (degree j) (chunkSize j) (blockCap j) xs*(3*rate hp (2*j^4)+56)

theorem clock_small (hp : VerticalHeap H D) {j} (hj : 256≤j) (xs : List ℝ) (room : xs.length≤2^(j+6)) :
    clock hp j xs≤(1100001*(800*hp.factor+4000))*(xs.length+2^j)*j := by
  have search := Addressed.endpoint_work hj xs room
  have split := split_epoch_work hj hp xs room
  let Y := (xs.length+2^j)*((800*hp.factor+4000)*j)
  have per : 210*j≤(800*hp.factor+4000)*j := Nat.mul_le_mul_right _ (by omega)
  have sum : xs.length*(210*j)≤Y := Nat.mul_le_mul (Nat.le_add_right ..) per
  have first : (Addressed.run (degree j) xs).time+xs.length*(70*j)≤Y := by
    apply le_trans (Nat.add_le_add_right search _)
    calc
      _ = xs.length*(210*j) := by ring
      _ ≤ _ := sum
  change _ ≤ 1100000*(xs.length+2^j)*((800*hp.factor+4000)*j) at split
  rw [Nat.mul_assoc] at split
  change _≤1100000*Y at split
  apply (Nat.add_le_add first split).trans
  change Y+1100000*Y ≤ _
  dsimp only [Y]; exact le_of_eq (by ring)

def used (g : ℕ) (s : Addressed.State) (x : ℝ) : Finset ℕ :=
  s.root.labels.toFinset ∪ ((Addressed.add g x s).ret.2.flatMap fun e => [e.sibling,e.parent]).toFinset

def touchedNodes (g : ℕ) (past : List ℝ) : List ℝ → Finset ℕ
  | [] => ∅
  | x::xs => used g (Addressed.run g past).ret x ∪ touchedNodes g (x::past) xs

theorem keys_work {j hp point bs A} (hj : 256≤j) (s : Mutable H) (r : Rep (D:=D) (H:=H) j hp point bs A s.toState)
    (fields : s.Valid) (few : bs.card≤blockCap j) (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint)
    (separate : PairSeparated (↑(bs.biUnion id) : Set Point)) (past xs : List ℝ)
    (track : s.endpoints=(Addressed.run (degree j) past).ret) (room : past.length+xs.length≤2^(j+6))
    (valid : ∀ x ∈ xs, x ∈ Set.Icc (-1) 1) (U : Finset ℕ) (support : touchedNodes (degree j) past xs ⊆ U) :
    let z := keys hp (degree j) point s xs
    let next := xs.reverse++past
    z.ret.endpoints=(Addressed.run (degree j) next).ret ∧
      z.time+bank hp (2*j^4) U z.ret.db+clock hp j past ≤ bank hp (2*j^4) U s.db+clock hp j next+1 := by
  let g := degree j
  let cap := 2*j^4
  let M := 3*rate hp cap+56
  induction xs generalizing s past with
  | nil => simp only [keys,List.reverse_nil,List.nil_append,track,true_and]; omega
  | cons x xs ih =>
    let one := insertKey hp g point s x
    let batch := Addressed.add g x s.endpoints
    let advance := x::past
    let rest := keys hp g point one.ret xs
    have on (_u : ℕ) (seen : _u ∈ used g s.endpoints x) : _u ∈ U := by
      apply support; apply Finset.mem_union_left; rwa [←track]
    have bill := key_work hj hp point s r fields x U few apart separate
      (fun u hu => on _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hu)))
      (fun e he => ⟨on _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e,he,by simp⟩))),
        on _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e,he,by simp⟩)))⟩)
    have step := Addressed.putExtent_ok (epoch_parameters hj).1 x s.endpoints r.tree s.extents fields
    have nextTree : one.ret.endpoints=(Addressed.run g advance).ret := by
      change (Addressed.putExtent g x s.endpoints s.extents).ret.1.1=_
      rw [step.1]; change (Addressed.add g x s.endpoints).ret.1=_
      rw [track]; rfl
    have left := insertKey_ok hj s fields r x (valid _ List.mem_cons_self)
    have remaining := ih one.ret left.2.1 left.1 advance nextTree (by simp only [List.length_cons] at room; change past.length+1+_≤_; omega)
      (fun a ha => valid a (List.mem_cons_of_mem _ ha)) (fun u hu => support (Finset.mem_union_right _ hu))
    have rev : (x::xs).reverse++past=xs.reverse++advance := by simp [advance]
    dsimp only
    rw [rev]; refine ⟨remaining.1,?_⟩
    have small : s.endpoints.root.forget.keys.length≤past.length := by
      rw [track,(Addressed.run_ok (epoch_parameters hj).1 past).2]; exact Cached.Root.run_size (epoch_parameters hj).1 past
    have depth := (Cached.Root.bounds (epoch_parameters hj).1 s.endpoints.root.forget r.tree.1).1.trans (Nat.add_le_add_right (Nat.log_mono_right small) 1)
    have logs := epoch_logs (n:=past.length) hj (by simp only [List.length_cons] at room; omega)
    have height : s.endpoints.root.forget.height≤4*j := by
      have low := Nat.mul_le_mul_left (Nat.log (degree j) past.length+2) (show 1≤degreeLog j from (by omega : 1≤5).trans logs.1)
      have top := logs.2.2.1; omega
    have fees := List.sum_le_sum (l:=batch.ret.2) (f:=splitUnits g (chunkSize j) bs.card (RootAddr s.endpoints.root))
      (g:=splitUnits g (chunkSize j) (blockCap j) (RootAddr s.endpoints.root)) (fun e _ => by
        unfold splitUnits; split_ifs
        · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _
        · rfl)
    have cost := Nat.mul_le_mul_right M fees
    let all := (batch.ret.2.map (splitUnits g (chunkSize j) (blockCap j) (RootAddr s.endpoints.root))).sum
    change one.time+bank hp cap U one.ret.db≤bank hp cap U s.db+batch.time+13*(s.endpoints.root.forget.height+1)+6+_*M at bill
    change _≤all*M at cost
    have clockStep : clock hp j advance=clock hp j past+batch.time+70*j+all*M := by
      unfold clock; simp only [advance,Addressed.run,List.length_cons,unitsHistory]
      rw [←track]
      dsimp only [batch,all,g,cap,M]; ring
    have later := remaining.2
    change rest.time+bank hp cap U rest.ret.db+clock hp j advance≤bank hp cap U one.ret.db+clock hp j (xs.reverse++advance)+1 at later
    rw [clockStep] at later
    change one.time+rest.time+1+bank hp cap U rest.ret.db+clock hp j past≤bank hp cap U s.db+clock hp j (xs.reverse++advance)+1
    dsimp only [g,cap,batch,one,rest] at bill cost later ⊢
    omega

end DCH.IntervalTree.Maintenance
