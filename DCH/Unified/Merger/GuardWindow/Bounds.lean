module

public import DCH.Unified.Merger.GuardWindow.Interior
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical


namespace Budget
open Set Overlay Historical GuardIndex
variable {S V T : Finset Point} {G : Finset Shortcut} {v : SpliceView}
local notation "Cert" => PointCertificate S V G
local notation "Eqn" => EdgeEquality S V G
local notation "End" => SiteEnd S V G
variable {Q : Finset (PointCertificate S V G)} {X : Finset (EdgeEquality S V G)}

inductive Gate (d : Bool) (Q : Finset Cert) (X : Finset Eqn) (c : ℝ) :
    Option Point → Option End → Prop
  | edge : Gate d Q X c none none
  | hit {x : Point} {p : End} (chosen : Choice d Q X x.1 c p) : Gate d Q X c (some x) (some p)

def within (d : Bool) (p : Option End) (z : End) :=
  ∀ a ∈ p, GuardIndex.key d a.point.1 ≤ GuardIndex.key d z.point.1

def wing (d : Bool) (A : Finset End) (x : Option Point) (p : Option End) :=
  A.filter fun z => within d p z ∧ ∃ l ∈ x, GuardIndex.key d z.point.1 ≤ GuardIndex.key d l.1

theorem fringe {x p c d} (gate : Gate d Q X c x p)
    (apart : (Q : Set Cert).PairwiseDisjoint PointCertificate.interval) :
    (wing d (ends Q X) x p).card ≤ 4 := by
  cases gate with
  | edge => simp [wing]
  | @hit x p ch =>
    let A := ends Q X
    let mid := A.filter fun z => GuardIndex.key d z.point.1 ∈
      Ioo (GuardIndex.key d p.point.1) (GuardIndex.key d x.1)
    let col (y : ℝ) := A.filter fun z => z.point.1 = y
    have n : mid.card ≤ 2 := by
      rcases ch.guardCase with h|h
      · exact near_ends d h apart
      simp [mid,Ioo_eq_empty_of_le h]
    have sub : wing d A (some x) (some p) ⊆ mid ∪ col p.point.1 ∪ col x.1 := by
      intro z hz
      obtain ⟨m,low,y,e,hi⟩ := Finset.mem_filter.mp hz
      have eq : x = y := Option.some.inj e
      subst y
      rcases hi.eq_or_lt with atX|before
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,key_inj d atX⟩)
      apply Finset.mem_union_left
      rcases (low p rfl).eq_or_lt with atP|after
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,(key_inj d atP).symm⟩)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,after,before⟩)
    have a : (col p.point.1).card ≤ 1 := end_uniq A _
    have b : (col x.1).card ≤ 1 := end_uniq A _
    have := Finset.card_union_le mid (col p.point.1)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by omega))

def segment (xs : List End) (p q : Option End) :=
  xs.filter fun z => decide (within false p z ∧ within true q z)

theorem bound {p q : Option End} {xs : List End} (edit : v.Valid V T)
    (l : Gate false Q X v.old.1 v.leftEnd p) (r : Gate true Q X v.old.1 v.rightEnd q)
    (nd : xs.Nodup) (indexed : ∀ z ∈ xs, z ∈ ends Q X)
    (cuts : ∀ k ∈ G, k.Local (upperClosure S) (upperClosure V))
    (gp : GeneralPosition (V ∪ S : Finset Point)) (dis : Disjoint V S)
    (sep : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (Q : Set Cert).PairwiseDisjoint PointCertificate.interval) :
    (segment xs p q).length ≤ 24 := by
  let A := wing false (ends Q X) v.leftEnd p
  let B := wing true (ends Q X) v.rightEnd q
  let C := (Q.filter fun c => v.InEdit c.origin.1).image SiteEnd.selected
  let D := (X.filter fun e => v.InEdit e.point.1).image SiteEnd.equality
  have a : A.card ≤ 4 := fringe l apart
  have b : B.card ≤ 4 := fringe r apart
  have c : C.card ≤ 12 := Finset.card_image_le.trans (selected edit sep apart)
  have d : D.card ≤ 4 := Finset.card_image_le.trans (contacts edit X cuts gp dis)
  have sub : (segment xs p q).toFinset ⊆ A ∪ B ∪ (C ∪ D) := by
    intro z hz
    obtain ⟨m,t⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
    obtain ⟨lo,hi⟩ := of_decide_eq_true t
    have ent := indexed z m
    by_cases inside : v.InEdit z.point.1
    · apply Finset.mem_union_right
      cases z with
      | selected a =>
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨selected_mem ent,inside⟩))
      | equality e =>
        have mem : e ∈ X := by simpa [ends] using ent
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem,inside⟩))
    apply Finset.mem_union_left
    unfold SpliceView.InEdit at inside
    rcases not_and_or.mp inside with u|u
    · push Not at u
      obtain ⟨x,e,h⟩ := u
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ent,lo,x,e,h⟩)
    push Not at u
    obtain ⟨x,e,h⟩ := u
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ent,hi,x,e,neg_le_neg h⟩)
  have count := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (show (segment xs p q).Nodup from nd.filter _)] at count
  have := Finset.card_union_le A B
  have := Finset.card_union_le C D
  have := Finset.card_union_le (A ∪ B) (C ∪ D)
  omega

end Budget

end DCH.Unified.Merger.GuardWindow
