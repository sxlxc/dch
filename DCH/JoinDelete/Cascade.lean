module

public import DCH.JoinDelete.Propagate
import Mathlib.Tactic

/-! Cleaning the list returned by a merger (§3.2). A dead record must be
removed at the node that exposes it, before the parent sees the list.
Recursive calls carry an output accumulator, so nested replacements do
not repeatedly copy the already inspected prefix. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset

/-- A physical deletion can also remove tombstones exposed strictly below
the current node. Every other old visible record and live record stays. -/
structure Removal (live : Point → Bool) (S T : Finset Point) (p : Point) : Prop where
  subset : T ⊆ S
  absent : p ∉ T
  preserve : ∀ q ∈ S, q ≠ p → (live q = true ∨ q ∈ vertexFinset S) → q ∈ T

def newlyVisible (S T : Finset Point) := (UpperChain T).filter fun q => decide (q ∉ UpperChain S)

theorem Removal.splice {live S T p} (step : Removal live S T p) {A B}
    (old : UpperChain S = A ++ p :: B) : UpperChain T = A ++ newlyVisible S T ++ B :=
  chain_splice step.absent (upperClosure_mono step.subset) (fun q hq ne =>
    step.preserve q (upperVertices_subset _ (mem_vertexFinset.mp hq)) ne (.inr hq)) old

/-- Costs count visits to returned locators and recursive physical removals.
Time spent *inside* a removal is charged by its own merger calls. The third
counter counts entries in the lists returned by these removals. -/
inductive CleanRun {σ : Type} (step : σ → Point → σ → List Point → Prop) (live : Point → Bool) :
    σ → List Point → List Point → σ → List Point → ℕ → ℕ → ℕ → Prop where
  | nil : CleanRun step live s [] acc s acc 0 0 0
  | keep (alive : live p = true) (tail : CleanRun step live s ps (p::acc) t out v d g) :
      CleanRun step live s (p::ps) acc t out (v+1) d g
  | drop (dead : live p = false) (del : step s p t fresh)
      (inside : CleanRun step live t fresh acc u mid v d g)
      (tail : CleanRun step live u ps mid z out w e k) :
      CleanRun step live s (p::ps) acc z out (v+w+1) (d+e+1) (g+k+fresh.length)

theorem CleanRun.counts {σ step live} {s t : σ} {ps acc out visits deaths generated}
    (run : CleanRun step live s ps acc t out visits deaths generated) :
    visits = ps.length + generated ∧ out.length + deaths = acc.length + visits := by
  induction run with
  | nil => simp
  | keep _ _ ih => simp only [List.length_cons] at *; omega
  | drop _ _ _ _ ih₁ ih₂ => simp only [List.length_cons] at *; omega

/-- Totality for a subtree whose physical erasures give exact raw reports.
The physical store shrinks during a cascade. Previously returned live
records, old vertices outside the affected interval, and the order of the
report survive every recursive erasure. -/
theorem clean_total {σ : Type} (store : σ → Finset Point) (live : Point → Bool)
    (step : σ → Point → σ → List Point → Prop) (allowed : σ → Prop)
    (remove : ∀ s, allowed s → ∀ p ∈ UpperChain (store s), live p = false →
      ∃ t, allowed t ∧ step s p t (newlyVisible (store s) (store t)) ∧
        Removal live (store s) (store t) p)
    (s : σ) (ok : allowed s) (pending acc A B : List Point)
    (chain : UpperChain (store s) = A ++ pending ++ B) :
    ∃ t reported visits deaths generated, allowed t ∧
      CleanRun step live s pending acc t (reported.reverse ++ acc) visits deaths generated ∧
      UpperChain (store t) = A ++ reported ++ B ∧
      (∀ q ∈ reported, live q = true) ∧ store t ⊆ store s ∧
      (∀ q ∈ store s, live q = true → q ∈ store t) := by
  cases hPending : pending with
  | nil => exact ⟨s,[],0,0,0,ok,.nil,by simpa [hPending] using chain,by simp,Subset.rfl,fun _ h _ => h⟩
  | cons p ps =>
    rw [hPending] at chain
    cases status : live p with
    | true =>
      have eq : UpperChain (store s) = (A ++ [p]) ++ ps ++ B := by simpa using chain
      obtain ⟨t,R,v,d,g,ht,run,hc,alive,sub,keep⟩ :=
        clean_total store live step allowed remove s ok ps (p::acc) (A++[p]) B eq
      refine ⟨t,p::R,v+1,d,g,ht,?_,?_,?_,sub,keep⟩
      · simpa using CleanRun.keep status run
      · simpa using hc
      · simpa using And.intro status alive
    | false =>
      have hit : p ∈ UpperChain (store s) := by rw [chain]; simp
      obtain ⟨t,ht,del,change⟩ := remove s ok p hit status
      let fresh := newlyVisible (store s) (store t)
      have eq : UpperChain (store t) = A ++ fresh ++ (ps ++ B) := by
        apply change.splice
        simpa using chain
      have small : (store t).card < (store s).card := card_lt_card <|
        Finset.ssubset_iff_subset_ne.mpr ⟨change.subset,fun e =>
          change.absent (e ▸ upperVertices_subset _ (mem_upperChain.mp hit))⟩
      obtain ⟨u,R,v,d,g,hu,first,hc,alive,sub,keep⟩ :=
        clean_total store live step allowed remove t ht fresh acc A (ps++B) eq
      have eq' : UpperChain (store u) = (A ++ R) ++ ps ++ B := by simpa using hc
      have small' : (store u).card < (store s).card := (card_le_card sub).trans_lt small
      obtain ⟨z,L,w,e,k,hz,last,hzChain,hzLive,hzSub,hzKeep⟩ :=
        clean_total store live step allowed remove u hu ps (R.reverse++acc) (A++R) B eq'
      refine ⟨z,R++L,v+w+1,d+e+1,g+k+fresh.length,hz,?_,?_,?_,hzSub.trans (sub.trans change.subset),?_⟩
      · simpa [List.reverse_append] using CleanRun.drop status del first last
      · simpa using hzChain
      · intro q hq
        exact (List.mem_append.mp hq).elim (alive q) (hzLive q)
      · intro q hq hLive
        exact hzKeep q (keep q (change.preserve q hq (fun e => by simp_all) (.inl hLive)) hLive) hLive
termination_by ((store s).card, pending.length)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ (by assumption) | exact Prod.Lex.right _ (by simp [hPending])

end DCH.JoinDelete
