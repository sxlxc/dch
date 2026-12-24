module

public import DCH.Merger.Machine.ReplaceAugmentPatch
import Mathlib.Tactic

/-! A concrete manager charges precisely the calls issued on its execution path. The retained-pivot branch incurs no additional charge. The other branch is one patch with an optional earlier change of owner. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
open Filter
open Specialized (Setting)
open Labelled (Core Allowed Managed)
open scoped Classical

inductive Meter.Added (M : Meter) (s : Setting) (v : Concrete s) (d : Bool)
    (id : ℕ) (L : List Point) : CallResult (Concrete s) → ℕ → Prop where
  | same {q : Point} {ref : ℕ}
      (lookup : (Labelled.entry v id L).ret=some (q,ref,true)) :
      M.Added s v d id L (Labelled.keep v id L) 0
  | edit {q : Point} {ref k : ℕ} {out : CallResult (Core s.inner)}
      (lookup : (Labelled.entry v id L).ret=some (q,ref,false))
      (patch : Patch M s v.core d ref L out k) :
      M.Added s v d id L (Labelled.publish v id q L out) k

variable {M : Meter} {s : Setting} {A : Finset Point}
  {I : Inputs} {d : Bool} {p : Point} {L : List Point}
  {v : Concrete s} {name : Point → ℕ} {ans : CallResult (Concrete s)}
local notation "after_" => Inputs.replace I d p L
local notation "range_" => Rim.Frame.full (Setting.outer s) (Setting.domain s)

theorem Meter.Added.run {id k : ℕ} (pay : M.Added s v d id L ans k) :
    (Specialized.ops s).replace v d id L ans := by
  cases pay with
  | same lookup => exact Labelled.Replace.same lookup
  | edit lookup patch => exact Labelled.Replace.edit lookup patch.run

theorem labelled (prices : Prices s A (M.charged s) (M.extra s) M.rate)
    (old : Covered s A I) (new_ : Covered s A after_) (ok : Allowed range_ I)
    (managed : Managed s.code v I name) (edit : LegalReplace I d p L)
    (next : Allowed range_ after_) (exec : Labelled.Replace s.code v d (name p) L ans) :
    (∃k,M.Added s v d (name p) L ans k) ∧ ∀k,M.Added s v d (name p) L ans k →
      k+M.extra s ans.state.core.raw ≤ M.extra s v.core.raw+M.rate*3*(1+L.length) := by
  obtain ⟨H,loc,bits,stored,links⟩ := managed
  have found := Labelled.entry_value ok edit (C:=s.code) (H:=H) (loc:=loc) (v:=v) links
  have patched (q : Point) (ref : ℕ) (out : CallResult (Core s.inner))
      (lookup : (Labelled.entry v (name p) L).ret=some (q,ref,false))
      (exec : Labelled.Patch s.code v.core d ref L out) :
      (∃k,Patch M s v.core d ref L out k) ∧ ∀k,Patch M s v.core d ref L out k →
        k+M.extra s out.state.raw ≤ M.extra s v.core.raw+M.rate*3*(1+L.length) := by
    rw [found,Option.some.injEq,Prod.mk.injEq] at lookup
    obtain ⟨pointer,gone⟩ := Prod.mk.inj lookup.2
    subst ref
    exact patch_spec prices old new_ ok bits stored edit next (of_decide_eq_false gone) exec
  constructor
  · cases exec with
    | same lookup => exact ⟨_,.same lookup⟩
    | edit lookup action =>
      obtain ⟨k,pay⟩ := (patched _ _ _ lookup action).1
      exact ⟨k,.edit lookup pay⟩
  · intro k paid
    cases paid with
    | same =>
      rw [Nat.zero_add]
      exact Nat.le_add_right _ _
    | edit lookup pay => exact (patched _ _ _ lookup pay.run).2 _ pay

theorem Meter.added_spec (M : Meter) (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (ok : I.Legal) (edit : LegalReplace I d p L) :
    ∀ᶠ s in (Online.scale.filter : Filter Setting),
      ∀(v : Concrete s) (name : Point → ℕ) (ans : CallResult (Concrete s)),
        I.points⊆s.domain → (I.replace d p L).points⊆s.domain → Specialized.rep s v I name →
        (Specialized.ops s).replace v d (name p) L ans →
        (∃k,M.Added s v d (name p) L ans k) ∧ ∀k,M.Added s v d (name p) L ans k →
          k+M.extra s ans.state.core.raw ≤
            M.extra s v.core.raw+M.rate*3*(1+L.length+ans.output.length) := by
  let A := I.points∪(I.replace d p L).points
  filter_upwards [M.calls A] with s prices v name ans fits now ready exec
  obtain ⟨idx,managed,same⟩ := ready
  rw [same p edit.exposed] at exec ⊢
  have old : Covered s A (s.outer.pad I) := ⟨I,Finset.subset_union_left,rfl⟩
  have new_ : Covered s A (s.outer.pad (I.replace d p L)) :=
    ⟨_,Finset.subset_union_right,rfl⟩
  have allowed := Specialized.allowed now edit.result
  rw [←s.bracket.commute fits edit.present L] at new_ allowed
  obtain ⟨total,cost⟩ := labelled prices old new_ (Specialized.allowed fits ok) managed
    (s.bracket.edit fits now edit) allowed exec
  exact ⟨total,fun k pay => (cost k pay).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)⟩

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
