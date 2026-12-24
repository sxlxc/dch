module

public import DCH.IntervalTree.CascadeLoad
public import DCH.IntervalTree.CleanCredit
import Mathlib.Tactic

/-! Cost all actual heap operations of an endpoint split cascade.
Intermediate buckets also satisfy the polylogarithmic size bound. The
low-level charge uses the old subtree's finite leaf endpoints; a single
separate term accounts for the all-real chunk at a root overflow. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed

theorem event_positive (g : ℕ) (x : ℝ) (p f h : ℕ) (t : Tree h) :
    ∀ e ∈ (grow g x p f h t).ret.events, 0<e.height := by
  induction h generalizing p f with
  | zero => by_cases eq : x=t.2 <;> by_cases lt : x<t.2 <;> simp [grow,eq,lt]
  | succ h ih =>
    let c := (Directory.seek x t.2.dir []).ret
    let z := (grow g x t.1 f h c.entry.data).ret
    let up := (t.2.repair g c (z.result.map (entry h))).ret
    change ∀ e ∈ (attach t.1 p z up).events, _
    cases up with
    | one => exact ih t.1 f c.entry.data
    | two l r =>
      intro e he; rcases List.mem_cons.mp he with rfl|below
      · exact Nat.zero_lt_succ _
      · exact ih _ _ c.entry.data e below

theorem add_positive (g : ℕ) (x : ℝ) (s : State) : ∀ e ∈ (add g x s).ret.2, 0<e.height := by
  cases s with | mk rt f =>
    cases rt with
    | empty => simp [add]
    | live h t => exact event_positive g x f (f+1) h t

theorem redirect_support (a b : ℝ) (es : List Event) (start : ℕ) (U : Finset ℕ) (inside : start ∈ U)
    (support : ∀ e ∈ es, e.sibling ∈ U ∧ e.parent ∈ U) : redirect a b es start ∈ U := by
  induction es with
  | nil => exact inside
  | cons e es ih =>
    have inU := ih (fun f hf => support f (List.mem_cons_of_mem _ hf))
    obtain ⟨sib,par⟩ := support e List.mem_cons_self
    change e.apply a b (redirect a b es start) ∈ U
    by_cases hit : redirect a b es start=e.old
    · have old := hit ▸ inU
      simp only [Event.apply,hit,ite_true,Event.dest]; split_ifs <;> assumption
    · simpa [Event.apply,hit] using inU

end DCH.IntervalTree.BTree.Addressed

namespace DCH.IntervalTree.Maintenance
open BTree Parametric Kinetic Finset Cslib.Algorithms.Lean
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def transient (bs g h : ℕ) := bs*(2*(2*g)*(2*h))+bs*(2*(2*h))

theorem degree_lower {j : ℕ} (hj : 256≤j) : j<16*degree j := by
  have p : 8 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have next := Nat.lt_pow_succ_log_self (by decide : 1<2) j
  have eq : Nat.log 2 j+1=degreeLog j+4 := by unfold degreeLog; omega
  change j < 2^(Nat.log 2 j+1) at next
  rw [eq,pow_add] at next; change j<16*2^degreeLog j
  simpa [Nat.mul_comm] using next

theorem transient_budget {j : ℕ} (hj : 256≤j) (bs : ℕ) (few : bs≤blockCap j) :
    2*transient bs (degree j) (chunkSize j)+1≤2*j^4 ∧ transient bs (degree j) (chunkSize j)≤65536*(degree j)^4 := by
  obtain ⟨hg,_,_,_,cap⟩ := epoch_parameters hj
  have cap' := Nat.mul_le_mul_right (2*chunkSize j) (Nat.mul_le_mul_right (2*degree j) (Nat.mul_le_mul_left 8 few))
  have less := Nat.mul_le_mul_left (bs*(2*(2*chunkSize j))) (show 1≤2*degree j by omega)
  have lim : transient bs (degree j) (chunkSize j)≤j^4 := by unfold transient; nlinarith
  have slack : 2*transient bs (degree j) (chunkSize j)≤j^4 := by unfold transient; nlinarith
  have grow := Nat.pow_le_pow_left (degree_lower hj).le 4
  have pos : 0<j^4 := pow_pos (by omega) _
  exact ⟨by omega,lim.trans (by simpa [mul_pow] using grow)⟩

theorem counts_bound {hp : VerticalHeap H D} {point s} (v : BucketMemory.Valid hp point s) (u : ℕ) (dense : ¬s.links.dirty u) :
    (BucketMemory.contents s u).card≤s.links.actual.count u ∧ s.links.actual.count u≤2*s.links.canonical.count u := by
  obtain ⟨_,a⟩ := v.1.1
  obtain ⟨_,c⟩ := v.1.2.1
  have pa := Registry.occupants_ok a u
  have pc := Registry.occupants_ok c u
  have pop := Registry.populations v.1 u
  have sub : BucketMemory.contents s u ⊆ (Registry.occupants s.links.actual u).image point := by
    intro p hp; obtain ⟨i,held,eq⟩ := (v.2.2 _ _).mp hp; exact mem_image.mpr ⟨i,(pa.2 i).mpr held,eq⟩
  have fixed : Registry.fixed s.links u ⊆ Registry.occupants s.links.canonical u := fun i hi => (pc.2 i).mpr ((pop.2.2.2.1 i).mp hi).2
  have smaller := card_le_card fixed; rw [pop.2.1,pc.1] at smaller
  refine ⟨(card_le_card sub).trans (card_image_le.trans pa.1.le),?_⟩
  unfold Registry.State.dirty at dense; omega

def splitUnits (g h blocks : ℕ) (root : Option ℕ) (e : Addressed.Event) :=
  65536*splitPrice g h e.height+1+(if root=some e.old then blocks*(2*(2*h)) else 0)

theorem split_counts {j} (hj : 256≤j) (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H)
    (tree : s.endpoints.Valid (degree j)) (bounded : ∀ y ∈ s.endpoints.root.forget.keys, y ∈ Set.Icc (-1) 1)
    (homes : s.Canonical) (valid : BucketMemory.Valid hp point s.db) (inj : s.Inj point)
    (bs : Finset (Finset Point)) (parts : ∀ B, Maintained.Partition B (chunkSize j)) (origin : s.Origin point bs parts)
    (few : bs.card≤blockCap j) (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint) (unique : PairSeparated (↑(bs.biUnion id) : Set Point))
    (x : ℝ) (pre : List Addressed.Event) (e : Addressed.Event) (tail : List Addressed.Event)
    (seq : (Addressed.add (degree j) x s.endpoints).ret.2=pre++e::tail) :
    (BucketMemory.splits hp point s.bounds s.db tail).ret.links.canonical.count e.old ≤
      splitUnits (degree j) (chunkSize j) bs.card (RootAddr s.endpoints.root) e := by
  let g := degree j
  let h := chunkSize j
  have low := cascade_load hp point s tree bounded homes valid inj bs parts origin apart unique x pre e tail seq
  have sub : tail.Sublist (Addressed.add g x s.endpoints).ret.2 := seq ▸ (List.sublist_cons_self ..).trans (List.sublist_append_right ..)
  have top := partial_size (epoch_parameters hj).1 hp point s tree bounded homes valid inj bs parts origin x tail sub e.old
  change _≤transient bs.card g h at top
  have high := top.trans (transient_budget hj bs.card few).2
  change (BucketMemory.splits hp point s.bounds s.db tail).ret.links.canonical.count e.old ≤ 65536*g^4 at high
  change (BucketMemory.splits hp point s.bounds s.db tail).ret.links.canonical.count e.old ≤ 2*(2*g)^e.height*(2*h)+(if RootAddr s.endpoints.root=some e.old then bs.card*(2*(2*h)) else 0) at low
  have pos := Addressed.add_positive g x s.endpoints e (seq ▸ List.mem_append_right _ List.mem_cons_self)
  by_cases small : e.height<4
  · have p : 2*(2*g)^e.height*(2*h)≤65536*splitPrice g h e.height := by
      interval_cases e.height <;> simp [splitPrice] <;> ring_nf <;> omega
    change (BucketMemory.splits hp point s.bounds s.db tail).ret.links.canonical.count e.old ≤ 65536*splitPrice g h e.height+1+(if RootAddr s.endpoints.root=some e.old then bs.card*(2*(2*h)) else 0); omega
  · have eq : splitPrice g h e.height=g^4 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
      rw [hk,Nat.add_comm 4 k]; rfl
    change (BucketMemory.splits hp point s.bounds s.db tail).ret.links.canonical.count e.old ≤ 65536*splitPrice g h e.height+1+(if RootAddr s.endpoints.root=some e.old then bs.card*(2*(2*h)) else 0); rw [eq]; omega

theorem split_cascade_work {j} (hj : 256≤j) (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H)
    (tree : s.endpoints.Valid (degree j)) (bounded : ∀ y ∈ s.endpoints.root.forget.keys, y ∈ Set.Icc (-1) 1)
    (homes : s.Canonical) (valid : BucketMemory.Valid hp point s.db) (inj : s.Inj point)
    (bs : Finset (Finset Point)) (parts : ∀ B, Maintained.Partition B (chunkSize j)) (origin : s.Origin point bs parts)
    (few : bs.card≤blockCap j) (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint) (unique : PairSeparated (↑(bs.biUnion id) : Set Point))
    (dense : ∀ u, ¬s.db.links.dirty u) (x : ℝ) (U : Finset ℕ)
    (old : ∀ u ∈ s.endpoints.root.labels, u ∈ U)
    (support : ∀ e ∈ (Addressed.add (degree j) x s.endpoints).ret.2, e.sibling ∈ U ∧ e.parent ∈ U) :
    let all := (Addressed.add (degree j) x s.endpoints).ret.2
    let z := BucketMemory.splits hp point s.bounds s.db all
    let cost := BucketMemory.rate hp (2*j^4)
    z.time+BucketMemory.credit hp U z.ret ≤ BucketMemory.credit hp U s.db+1+
      (all.map (splitUnits (degree j) (chunkSize j) bs.card (RootAddr s.endpoints.root))).sum*(3*cost+56) := by
  let g := degree j
  let K := BucketMemory.rate hp (2*j^4)
  let units := splitUnits g (chunkSize j) bs.card (RootAddr s.endpoints.root)
  let all := (Addressed.add g x s.endpoints).ret.2
  have metric (tail : List Addressed.Event) (prefix_ : List Addressed.Event) (seq : all=prefix_++tail) :
      let out := BucketMemory.splits hp point s.bounds s.db tail
      out.time+BucketMemory.credit hp U out.ret ≤ BucketMemory.credit hp U s.db+1+(tail.map units).sum*(3*K+56) := by
    induction tail generalizing prefix_ with
    | nil => change 1+BucketMemory.credit hp U s.db ≤ BucketMemory.credit hp U s.db+1+0*(3*K+56); omega
    | cons e xs ih =>
      let mid := (BucketMemory.splits hp point s.bounds s.db xs).ret
      let next := BucketMemory.split hp point s.bounds mid e
      have sub : (e::xs).Sublist all := seq ▸ List.sublist_append_right ..

      have ⟨v,oldHome,_⟩ := BucketMemory.splits_ok hp point s.bounds s.db valid xs
      have ⟨v',_,_,price⟩ := BucketMemory.split_ok hp point s.bounds mid v e
      have costBound (u) := partial_size (epoch_parameters hj).1 hp point s tree bounded homes valid inj bs parts origin x (e::xs) sub u
      have memBound (u) := counts_bound v' u (BucketMemory.splits_density hp point s.bounds s.db valid (e::xs) u (dense u))
      have cap := (transient_budget hj bs.card few).1
      have work := price U (2*j^4) (fun i _ k hk => by
        have eq := congrFun oldHome i
        change mid.links.canonical.owner i=_ at eq
        change (mid.links.canonical.owner i).map (e.apply (s.bounds i).1 (s.bounds i).2)=some k at hk
        rw [eq] at hk
        cases prev : s.db.links.canonical.owner i with
        | none => simp [BucketMemory.finalHome,prev] at hk
        | some addr =>
          have allowed_ :=  Addressed.redirect_support (s.bounds i).1 (s.bounds i).2 (e::xs) addr U
            (old _ (Addressed.Root.owns_label (homes i _ prev).2)) (fun f hf => support f (sub.mem hf))
          apply (show Addressed.redirect _ _ (e::xs) addr=k from ?_) ▸ allowed_
          simpa [BucketMemory.finalHome,prev,Addressed.redirect] using hk) (fun k _ => by
            have n := (memBound k).1.trans ((memBound k).2.trans (Nat.mul_le_mul_left 2 (costBound k)))
            exact (Nat.add_le_add_right n 1).trans cap)
      let n := mid.links.canonical.count e.old
      have count : n ≤ units e := split_counts hj hp point s tree bounded homes valid inj bs parts origin few apart unique x prefix_ e xs seq
      have actual := (counts_bound v e.old (BucketMemory.splits_density hp point s.bounds s.db valid xs e.old (dense e.old))).2
      change mid.links.actual.count e.old ≤ 2*n at actual
      change next.time+BucketMemory.credit hp U next.ret ≤ BucketMemory.credit hp U mid+(mid.links.actual.count e.old+1)*K+50*n+5 at work
      have prior := ih (prefix_++[e]) (by simpa using seq)
      have one : 1≤units e := by dsimp [units,splitUnits]; omega
      have coeff := Nat.mul_le_mul_right K (show mid.links.actual.count e.old+1≤3*units e by omega)
      change (BucketMemory.splits hp point s.bounds s.db xs).time+BucketMemory.credit hp U mid ≤ _ at prior
      change _+next.time+1+BucketMemory.credit hp U next.ret ≤ _+1+((e::xs).map units).sum*(3*K+56)
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]; nlinarith
  exact metric all [] rfl

end DCH.IntervalTree.Maintenance
