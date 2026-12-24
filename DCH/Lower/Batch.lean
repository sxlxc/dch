module

public import DCH.Lower.Calls
public import DCH.Lower.Components

/-! Executing the two membership batches of Section 11 with a persistent
machine configuration, real registers, and pooled amortized credit. -/

@[expose] public section

namespace DCH.Lower

open RealRAM

theorem MembershipBatch.append {C : Type} {P : MembershipProgram C} {s u v ops more bs ans c d}
    (one : MembershipBatch P s ops bs u c) (two : MembershipBatch P u more ans v d) :
    MembershipBatch P s (ops ++ more) (bs ++ ans) v (c+d) := by
  induction one with
  | nil => simpa using two
  | cons first _ ih => simpa [Nat.add_assoc] using MembershipBatch.cons first (ih two)

theorem MembershipSpec.run_inserts {C : Type} {P : MembershipProgram C} {kin rep}
    (spec : MembershipSpec P kin rep) (xs : List ℝ) {s S t} (hs : rep s S t) :
    ∃ bs final cost, MembershipBatch P s (xs.map .insert) bs final cost ∧
      bs.length = xs.length ∧ rep final (S ∪ xs.toFinset) t := by
  induction xs generalizing s S with
  | nil => exact ⟨[],s,0,.nil _,rfl,by simpa using hs⟩
  | cons a as ih =>
    have legal : (MembershipOp.insert a).legal kin t := by cases t <;> trivial
    obtain ⟨b,u,c,hcall⟩ := spec.total s S t _ hs legal
    have hu := (spec.correct s S t _ hs legal b u c hcall).2
    obtain ⟨bs,v,d,more,hbs,hv⟩ := ih hu
    refine ⟨b::bs,v,c+d,.cons hcall more,by simp [hbs],?_⟩
    simpa [MembershipOp.apply, MembershipOp.nextTime, Finset.union_insert] using hv

noncomputable def memberBits (S : Finset ℝ) (ys : List ℝ) : List Bool :=
  ys.map (fun a => decide (a ∈ S))

theorem MembershipSpec.run_queries {C : Type} {P : MembershipProgram C} {kin rep}
    (spec : MembershipSpec P kin rep) (ys : List ℝ) {s S t} (hs : rep s S t)
    (ht : kin = true → ∀ a ∈ ys, ∀ t' ∈ t, t' ≤ a)
    (hmono : kin = true → ys.Pairwise (· ≤ ·)) :
    ∃ final cost, MembershipBatch P s (ys.map .member) (memberBits S ys) final cost := by
  induction ys generalizing s t with
  | nil => exact ⟨s,0,.nil _⟩
  | cons a as ih =>
    have legal : (MembershipOp.member a).legal kin t := by
      cases t with
      | none => trivial
      | some t' => exact fun h => ht h a (by simp) t' rfl
    obtain ⟨b,u,c,hcall⟩ := spec.total s S t _ hs legal
    obtain ⟨hb,hu⟩ := spec.correct s S t _ hs legal b u c hcall
    have he : b = decide (a ∈ S) := by
      change (b = true ↔ a ∈ S) at hb
      cases b <;> simp_all
    have ht' (hk : kin = true) : ∀ y ∈ as, ∀ t' ∈ (some a : Option ℝ), t' ≤ y := by
      intro y hy t' hmem
      have : t' = a := Option.some.inj hmem.symm
      exact this ▸ ((List.pairwise_cons.mp (hmono hk)).1 y hy)
    obtain ⟨v,d,hrest⟩ := ih hu ht' (fun hk => (List.pairwise_cons.mp (hmono hk)).2)
    obtain rfl := he
    exact ⟨v,c+d,.cons hcall hrest⟩

theorem MembershipSpec.run_batch {C : Type} {P : MembershipProgram C} {kin rep}
    (spec : MembershipSpec P kin rep) (xs ys : List ℝ)
    (hmono : kin = true → ys.Pairwise (· ≤ ·)) :
    ∃ discarded final cost,
      MembershipBatch P P.empty (xs.map .insert ++ ys.map .member)
        (discarded ++ memberBits xs.toFinset ys) final cost ∧ discarded.length = xs.length := by
  obtain ⟨bs,s,c,hi,hl,hrep⟩ := spec.run_inserts xs spec.empty
  simp only [Finset.empty_union] at hrep
  obtain ⟨v,d,hq⟩ := spec.run_queries ys hrep (by simp) hmono
  exact ⟨bs,v,c+d,hi.append hq,hl⟩

theorem all_false_iff_disjoint (xs ys : List ℝ) :
    (true ∉ memberBits xs.toFinset ys) ↔ ∀ b ∈ ys, b ∉ xs := by
  simp [memberBits]

end DCH.Lower
