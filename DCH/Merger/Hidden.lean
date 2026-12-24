module

public import DCH.Merger.Splice
import Mathlib.Tactic

/-! # The hidden interval in a merger with a visible singleton -/

@[expose] public section

namespace DCH.Merger

theorem tangentScan_prefix (c u : Point) (tail : List Point) :
    (tangentScan c u tail).1.IsPrefix tail := by
  induction tail generalizing u with
  | nil => exact List.prefix_rfl
  | cons q tail ih =>
    simp only [tangentScan]
    split
    · obtain ⟨t,ht⟩ := ih q
      exact ⟨t,by simp [ht]⟩
    · exact List.nil_prefix

theorem startLeft_prefix (c : Point) (u : Option Point) (H : List Point) :
    (startLeft c u H).1.IsPrefix H := by
  cases u with
  | some u => exact tangentScan_prefix c u H
  | none =>
    cases H with
    | nil => exact List.prefix_rfl
    | cons q tail =>
      simp only [startLeft]
      split
      · obtain ⟨t,ht⟩ := tangentScan_prefix c q tail
        exact ⟨t,by simp [ht]⟩
      · exact List.nil_prefix

theorem tangentScanRight_prefix (c u : Point) (tail : List Point) :
    (tangentScanRight c u tail).1.IsPrefix tail := by
  induction tail generalizing u with
  | nil => exact List.prefix_rfl
  | cons q tail ih =>
    simp only [tangentScanRight]
    split
    · obtain ⟨t,ht⟩ := ih q
      exact ⟨t,by simp [ht]⟩
    · exact List.nil_prefix

theorem startRight_prefix (c : Point) (u : Option Point) (H : List Point) :
    (startRight c u H).1.IsPrefix H := by
  cases u with
  | some u => exact tangentScanRight_prefix c u H
  | none =>
    cases H with
    | nil => exact List.prefix_rfl
    | cons q tail =>
      simp only [startRight]
      split
      · obtain ⟨t,ht⟩ := tangentScanRight_prefix c q tail
        exact ⟨t,by simp [ht]⟩
      · exact List.nil_prefix

private theorem walk_of_cut {B : Finset Point} {pre : List Point} {u : Point} {tail : List Point}
    (h : BaseChain B (pre ++ u::tail)) : Walk B u tail := by
  induction tail generalizing pre u with
  | nil => exact .nil
  | cons v tail ih =>
    have hn := links_valid h
    refine .step hn.next_ok (ih (pre := pre++[u]) (by simpa using h))

private theorem reverse_walk_of_cut {B : Finset Point} {post : List Point} {u : Point} {front : List Point}
    (h : BaseChain B (front.reverse ++ u::post)) : BackWalk B u front := by
  induction front generalizing post u with
  | nil => exact .nil
  | cons v tail ih =>
    have h' : BaseChain B (tail.reverse ++ v::u::post) := by simpa using h
    have hn := links_valid h'
    refine .step hn.next_ok (ih (post := u::post) h')

private theorem walk_take {B : Finset Point} {u : Point} {H T : List Point}
    (h : Walk B u (H++T)) : Walk B u H := by
  induction H generalizing u with
  | nil => exact .nil
  | cons q H ih =>
    cases h with
    | step he hw => exact .step he (ih hw)

private theorem backWalk_take {B : Finset Point} {u : Point} {H T : List Point}
    (h : BackWalk B u (H++T)) : BackWalk B u H := by
  induction H generalizing u with
  | nil => exact .nil
  | cons q H ih =>
    cases h with
    | step he hw => exact .step he (ih hw)

theorem windows_of_split {B : Finset Point} {P H Q : List Point} (h : BaseChain B (P ++ H ++ Q)) :
    LeftWindow B P.getLast? H ∧ RightWindow B Q.head? H.reverse := by
  constructor
  · cases hl : P.getLast? with
    | none =>
      obtain rfl := List.getLast?_eq_none_iff.mp hl
      cases H with
      | nil => trivial
      | cons v H =>
        have hb : BaseChain B ([] ++ v::(H++Q)) := by simpa using h
        have hn := links_valid hb
        refine ⟨hn.vertex,fun q hq => ?_,walk_take (walk_of_cut hb)⟩
        exact hn.prev_ok q ((hb.vertices q).mp ((hb.inputs q).mpr hq))
    | some u =>
      obtain ⟨pre,rfl⟩ := List.getLast?_eq_some_iff.mp hl
      have hb : BaseChain B (pre ++ u::(H++Q)) := by simpa [List.append_assoc] using h
      exact walk_take (walk_of_cut hb)
  · cases hr : Q.head? with
    | none =>
      obtain rfl := List.head?_eq_none_iff.mp hr
      generalize hv : H.reverse = R
      cases R with
      | nil => trivial
      | cons v T =>
        have he : H = T.reverse ++ [v] := by simpa using congrArg List.reverse hv
        have hb : BaseChain B ((T ++ P.reverse).reverse ++ v::[]) := by
          simpa [he,List.append_assoc] using h
        have hn := links_valid hb
        refine ⟨hn.vertex,fun q hq => ?_,backWalk_take (reverse_walk_of_cut hb)⟩
        exact hn.next_ok q ((hb.vertices q).mp ((hb.inputs q).mpr hq))
    | some u =>
      obtain ⟨post,rfl⟩ := List.head?_eq_some_iff.mp hr
      have hb : BaseChain B ((H.reverse ++ P.reverse).reverse ++ u::post) := by simpa using h
      exact backWalk_take (reverse_walk_of_cut hb)

theorem prefix_suffix_split {P Q L : List Point} (hp : P.IsPrefix L)
    (hq : Q.IsSuffix L) (sep : ∀ x ∈ P, x ∉ Q) : ∃ H, L = P++H++Q := by
  induction P generalizing L with
  | nil =>
    obtain ⟨H,hH⟩ := hq
    exact ⟨H,by simpa using hH.symm⟩
  | cons p P ih =>
    obtain ⟨S,rfl⟩ := hp
    obtain ⟨K,hK⟩ := hq
    cases K with
    | nil =>
      have he : Q = p::(P++S) := by simpa using hK
      exact (sep p (.head _) (by simp [he])).elim
    | cons x K =>
      obtain ⟨_,hs⟩ := List.cons.inj hK
      obtain ⟨H,hH⟩ := ih (List.prefix_append P S) ⟨K,hs⟩
        (fun q hq => sep _ (List.mem_cons_of_mem _ hq))
      exact ⟨H,by simpa using hH⟩

/-- A visible disjoint singleton cuts its partner into a visible prefix, a
single hidden interval, and a visible suffix. The boundary fingers produced
by the two scans are precisely the anchors in the next replacement. -/
theorem visible_singleton_window {B : Finset Point} {L : List Point} (base : BaseChain B L)
    {c : Point} (fresh : c ∉ B) (hc : c ∈ upperVertices (insert c B : Finset Point)) :
    let P := (startLeft c none L).1
    let Q := (startRight c none L.reverse).1.reverse
    ∃ H, L = P++H++Q ∧ HiddenInterval B c H P.getLast? Q.head? := by
  classical
  obtain ⟨hl,hr⟩ := windows_of_split (P := []) (Q := []) (H := L) (by simpa using base)
  obtain ⟨hP,_⟩ := startLeft_correct c hl
  obtain ⟨hR,_⟩ := startRight_correct c hr
  simp only [List.getLast?_nil] at hP
  simp only [List.head?_nil] at hR
  let P := (startLeft c none L).1
  let Q := (startRight c none L.reverse).1.reverse
  have hp (q : Point) : q ∈ P ↔ q ∈ L ∧ q.1 < c.1 ∧ q ∈ upperVertices (insert c B : Finset Point) := by
    dsimp only [P]; rw [hP]; simp
  have hq (q : Point) : q ∈ Q ↔ q ∈ L ∧ c.1 < q.1 ∧ q ∈ upperVertices (insert c B : Finset Point) := by
    dsimp only [Q]; rw [hR]; simp
  have hpref := startLeft_prefix c none L
  have hsuff : Q.IsSuffix L := by simpa [Q] using (startRight_prefix c none L.reverse).reverse
  obtain ⟨H,hsplit⟩ := prefix_suffix_split hpref hsuff
    (fun x h₁ h₂ => ((hp x).mp h₁).2.1.asymm (((hq x).mp h₂).2.1))
  refine ⟨H,hsplit,?_⟩
  have whole : BaseChain B (P++H++Q) := hsplit ▸ base
  obtain ⟨whL,whR⟩ := windows_of_split whole
  have ordered := whole.increasing
  obtain ⟨hpH,hQ,hPQ⟩ := List.pairwise_append.mp ordered
  obtain ⟨_,hH,hPH⟩ := List.pairwise_append.mp hpH
  refine ⟨?_,hH,whL,whR⟩
  intro q
  constructor
  · intro hm
    have hqL : q ∈ L := by rw [hsplit]; simp [hm]
    have hb := (base.inputs q).mp hqL
    refine ⟨hb,?_⟩
    intro huv
    rcases lt_trichotomy q.1 c.1 with hlt | he | hgt
    · have hqP := (hp q).mpr ⟨hqL,hlt,huv⟩
      exact (lt_irrefl _) (hPH q hqP q hm)
    · exact fresh ((upperVertex_x_injective huv hc he) ▸ hb)
    · have hqQ := (hq q).mpr ⟨hqL,hgt,huv⟩
      exact (lt_irrefl _) (hPQ q (List.mem_append_right _ hm) q hqQ)
  · rintro ⟨hb,hn⟩
    have hqL := (base.inputs _).mpr hb
    rw [hsplit] at hqL
    rcases List.mem_append.mp hqL with hq₁ | hqQ
    · rcases List.mem_append.mp hq₁ with hqP | hqH
      · exact (hn ((hp q).mp hqP).2.2).elim
      · exact hqH
    · exact (hn ((hq q).mp hqQ).2.2).elim

end DCH.Merger
