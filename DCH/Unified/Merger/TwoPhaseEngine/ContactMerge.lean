module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactTrail
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

variable {xs ys : List Loc} {A B : ℝ → ℝ} {x y : ℝ}
  {a b c d l r u v : Loc} {n m : ℕ}

structure Sweep (f : Heap) (east : Bool) (τ : Params) (xs ys : List Loc) (A B : ℝ → ℝ)
    (x y : ℝ) : Prop where
  signs : Signs τ xs ys
  top : ∀ a ∈ xs, TaggedPointRow f a.cache a.point
  bottom : ∀ b ∈ ys, TaggedPointRow f b.cache b.point
  width : x < y
  above : ∀ z ∈ Set.Ioo x y, B z < A z
  contact : A y = B y

theorem Sweep.walk (g : Sweep f east τ xs ys A B x y)
    (one : Trail true f east τ xs A y l r a b n) (two : Trail false f east τ ys B y u v c d m)
    (xb : x < col east τ b) (xd : x < col east τ d)
    (ad : col east τ a ≤ col east τ d) (cb : col east τ c ≤ col east τ b) :
    Walk f east ⟨a,b,c,d⟩ ⟨l,r,u,v⟩ (n+m+1) := by
  generalize len : n+m = size
  induction size using Nat.strong_induction_on generalizing n m a b c d with
  | h size ih =>
    subst size
    have ab := one.segment
    have cd := two.segment
    have rows : (Exact.Query.mk a b c d).ready f :=
      ⟨g.top _ ab.left,g.top _ ab.right,g.bottom _ cd.left,g.bottom _ cd.right⟩
    have choose := nearer (a:=a) (c:=c) east (g.signs.ends _ ab.right _ cd.right)
    have left := first_above ab.width cd.width (g.signs.first _ ab.right _ cd.left _ cd.right)
    have right := second_above ab.width cd.width (g.signs.second _ cd.right _ ab.left _ ab.right)
    by_cases last : y ≤ col east τ b ∧ y ≤ col east τ d
    · obtain ⟨rfl,rfl,rfl,p⟩ := one.endpoints last.1
      obtain ⟨rfl,rfl,rfl,q⟩ := two.endpoints last.2
      have after_ := crossed ab cd p q g.width g.above g.contact
      refine .last rows (.stop ?_)
      cases bit east ⟨a,b,c,d⟩ none
      · exact Bool.eq_false_iff.mpr (mt right.mp (after_ _ q.2).not_ge)
      exact Bool.eq_false_iff.mpr (mt left.mp (after_ _ p.2).not_ge)
    by_cases cmp : col east τ b ≤ col east τ d
    · have by_ : col east τ b < y := lt_of_not_ge fun le => last ⟨le,le.trans cmp⟩
      obtain ⟨e,k,rfl,hop,tail⟩ := one.more by_
      have above := g.above _ ⟨xb,by_⟩
      rw [←ab.onEdge _ ⟨ab.width.le,le_rfl⟩,←cd.onEdge _ ⟨cb,cmp⟩] at above
      rw [show k+1+m+1 = k+m+1+1 by omega]
      exact .step rows (.step true (choose.mpr cmp) (left.mpr above.le) hop)
        (ih (k+m) (by omega) tail two (xb.trans tail.segment.width) xd cmp (cb.trans tail.segment.width.le) rfl)
    have db := lt_of_not_ge cmp
    have dy : col east τ d < y := lt_of_not_ge fun le => last ⟨le.trans db.le,le⟩
    obtain ⟨e,k,rfl,hop,tail⟩ := two.more dy
    have above := g.above _ ⟨xd,dy⟩
    rw [←ab.onEdge _ ⟨ad,db.le⟩,←cd.onEdge _ ⟨cd.width.le,le_rfl⟩] at above
    rw [show n+(k+1)+1 = n+k+1+1 by omega]
    exact .step rows (.step false (Bool.eq_false_iff.mpr (mt choose.mp cmp)) (right.mpr above.le) hop)
      (ih (n+k) (by omega) one tail xb (xd.trans tail.segment.width) (ad.trans tail.segment.width.le) db.le rfl)

/-- The scan returns the four caches of the two edges through the contact.
Its actual comparison count is one more than the total number of hops. -/
theorem Sweep.runs (g : Sweep f east τ xs ys A B x y)
    (one : Trail true f east τ xs A y l r a b n) (two : Trail false f east τ ys B y u v c d m)
    (ab : col east τ a ≤ x ∧ x < col east τ b)
    (cd : col east τ c ≤ x ∧ x < col east τ d)
    (cur : At s ⟨a,b,c,d⟩) (inc : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (scan east).Runs s t (charge east*(n+m+1)) s.size ∧
      Hardware.Audited (scan east) s t (charge east*(n+m+1)) s.size ∧
      t.heap = s.heap ∧ At t ⟨l,r,u,v⟩ ∧ Signal t false :=
  scan_runs (g.walk one two ab.2 cd.2 (ab.1.trans cd.2.le) (cd.1.trans ab.2.le)) cur inc

end DCH.Unified.Merger.TwoPhaseEngine.Contact
