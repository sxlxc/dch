module

public import DCH.Merger.LocalClipRoof
import Mathlib.Tactic

/-! Materialize the modified outer array directly from the replacement
list, its two optional guards and three saved old cut-owner references.
The work is linear in the new inputs even for an arbitrarily long
unchanged prefix or suffix. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Overlay
open scoped Classical

variable {T U : Finset Point} {H : Finset Shortcut} {v : SpliceView}

def patch (v : SpliceView) : List Point := v.leftEnd.toList ++ v.fresh ++ v.rightEnd.toList

theorem patch_length (v : SpliceView) : v.patch.length ≤ v.fresh.length+2 := by
  cases hl : v.leftEnd <;> cases hr : v.rightEnd <;> simp [patch,hl,hr]

theorem Valid.new_patch (hv : v.Valid T U) : UpperChain U=v.prefixPart++v.patch++v.suffixPart := by
  rw [←hv.after.canonical]; simp [newList,patch,List.append_assoc]

theorem Valid.fresh_column (hv : v.Valid T U) (p : Point) (inside : p∈v.fresh) : v.InEdit p.1 := by
  have sorted := upperChain_increasing U
  rw [hv.new_patch] at sorted
  have mid := (List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.1
  change (v.leftEnd.toList++v.fresh++v.rightEnd.toList).Pairwise _ at mid
  have ⟨leftPart,_,right⟩ := List.pairwise_append.mp mid
  refine ⟨fun l pos => (List.pairwise_append.mp leftPart).2.2 l (by simpa using pos) p inside,
    fun r pos => right p (List.mem_append_right _ inside) r (by simpa using pos)⟩

structure AnchorOwners (v : SpliceView) where
  left : Option Shortcut
  center : Option Shortcut
  right : Option Shortcut

def AnchorOwners.candidates (a : AnchorOwners v) : List Shortcut :=
  a.left.toList++a.center.toList++a.right.toList

theorem AnchorOwners.candidates_length (a : AnchorOwners v) : a.candidates.length ≤ 3 := by
  cases a with | mk l c r => cases l <;> cases c <;> cases r <;> simp [candidates]

def AnchorOwners.Correct (a : AnchorOwners v) (H : Finset Shortcut) : Prop :=
  (MarkedVertex.mk (v.leftEnd.getD v.old) a.left).Valid H ∧
  (MarkedVertex.mk v.old a.center).Valid H ∧
  (MarkedVertex.mk (v.rightEnd.getD v.old) a.right).Valid H

theorem cut_above_endpoint {l r p : Point} (e : Adjacent (upperVertices T) l r) (span : p.1∈Icc l.1 r.1)
    (old : p∈upperClosure T) (k : Shortcut) (active : k.height p.1<p.2) :
    k.height l.1 < l.2 ∨ k.height r.1 < r.2 := by
  by_contra! no
  have seg := chord_graph e.2.2.1 span
  have upper := (mem_upperClosure_over_edge (p:=p) e span).mp old
  have plane := k.convex_halfplane.segment_subset (show l ∈ k.halfplane from no.1) (show r ∈ k.halfplane from no.2) seg
  change edgeHeight l r p.1 ≤ k.height p.1 at plane
  exact active.not_ge (upper.trans plane)

theorem AnchorOwners.sufficient (a : AnchorOwners v) (owners : a.Correct H) (hv : v.Valid T U)
    (shrinks : upperClosure U ⊆ upperClosure T) (p : Point) (inside : p ∈ v.patch) (k : Shortcut) :
    k∈H ∧ k.height p.1<p.2 → k∈a.candidates := by
  rintro ⟨member,active⟩
  have left {l} (eq : v.leftEnd=some l) (high : k.height l.1<l.2) : k∈a.candidates := by
    have old := owners.1 k
    simp only [eq,Option.getD_some] at old
    exact List.mem_append_left _ (List.mem_append_left _ (Option.mem_toList.mpr (old.mpr ⟨member,high⟩)))
  have center (high : k.height v.old.1<v.old.2) : k∈a.candidates :=
    List.mem_append_left _ (List.mem_append_right _ (Option.mem_toList.mpr ((owners.2.1 k).mpr ⟨member,high⟩)))
  have right {r} (eq : v.rightEnd=some r) (high : k.height r.1<r.2) : k∈a.candidates := by
    have old := owners.2.2 k
    simp only [eq,Option.getD_some] at old
    exact List.mem_append_right _ (Option.mem_toList.mpr (old.mpr ⟨member,high⟩))
  rcases List.mem_append.mp inside with first|last
  · rcases List.mem_append.mp first with past|fresh
    · exact left (Option.mem_toList.mp past) active
    have vert : p∈upperVertices U := mem_upperChain.mp (hv.new_patch ▸ List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_append_right _ fresh))))
    have old := shrinks vert.1
    rcases hv.incident_column old (hv.fresh_column p fresh) with ⟨l,hl,span,_⟩ | ⟨r,hr,span,_⟩ | ⟨_,column⟩
    · exact (cut_above_endpoint (hv.old_left_link hl) span old k active).elim (left hl) center
    · exact (cut_above_endpoint (hv.old_right_link hr) span old k active).elim center (right hr)
    · have atOld : (v.old.1,p.2) ∈ upperClosure T := by simpa [←column] using old
      exact center (column ▸ active.trans_le (upperVertex_top hv.old_vertex atOld))
  · exact right (Option.mem_toList.mp last) active

theorem AnchorOwners.sound (a : AnchorOwners v) (owners : a.Correct H) {k : Shortcut} (mem : k∈a.candidates) :
    k∈H := by
  rcases List.mem_append.mp mem with l|r
  · rcases List.mem_append.mp l with l|c
    · exact ((owners.1 _).mp (Option.mem_toList.mp l)).1
    · exact ((owners.2.1 _).mp (Option.mem_toList.mp c)).1
  · exact ((owners.2.2 _).mp (Option.mem_toList.mp r)).1

def AnchorOwners.mark (a : AnchorOwners v) (p : Point) : MarkedVertex :=
  ⟨p,a.candidates.find? (fun k => decide (k.height p.1<p.2))⟩

theorem AnchorOwners.mark_valid (a : AnchorOwners v) (owners : a.Correct H) (hv : v.Valid T U)
    (shrinks : upperClosure U ⊆ upperClosure T)
    (dis : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) (p : Point) (mem : p∈v.patch) :
    (a.mark p).Valid H := by
  intro k
  change a.candidates.find? _=some k ↔ k∈H ∧ k.height p.1<p.2
  constructor
  · intro hit
    have test := List.find?_some hit
    exact ⟨a.sound owners (List.mem_of_find?_eq_some hit),of_decide_eq_true test⟩
  · intro active
    let test := fun k : Shortcut => decide (k.height p.1<p.2)
    have present : (a.candidates.find? test).isSome := List.find?_isSome.mpr ⟨k,a.sufficient owners hv shrinks p mem k active,decide_eq_true active.2⟩
    obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp present
    have hs := a.sound owners (List.mem_of_find?_eq_some found)
    have top : s.height p.1<p.2 := of_decide_eq_true (show test s=true from List.find?_some found)
    have origin : p∈upperClosure T := shrinks (mem_upperChain.mp (hv.new_patch ▸ List.mem_append_left _ (List.mem_append_right _ mem))).1
    have line (j : Shortcut) (lt : j.height p.1<p.2) : p.1∈j.extent (upperClosure T) := by
      obtain ⟨y,hi,base⟩ := origin
      exact ⟨y,lt.le.trans hi,base⟩
    have same : s=k := by
      by_contra neq
      exact Set.disjoint_left.mp (dis hs active.1 neq) (line _ top) (line _ active.2)
    rwa [←same]

def AnchorOwners.array (a : AnchorOwners v) : List Point × ℕ :=
  let V := v.patch.map a.mark
  let out := Scan.build (allCutSamples V)
  (out.1,(a.candidates.length+5)*V.length+out.2)

theorem AnchorOwners.array_correct (a : AnchorOwners v) (owners : a.Correct H) (hv : v.Valid T U)
    (shrinks : upperClosure U ⊆ upperClosure T) (dis : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    a.array.1=UpperChain (discretize v.patch.toFinset H) ∧
    (∀ x, Spans v.patch x → roof a.array.1 x=roof (UpperChain (discretize U H)) x) ∧
    a.array.2 ≤ 14*(v.fresh.length+2) := by
  let V := v.patch.map a.mark
  have orig : V.map MarkedVertex.p=UpperChain v.patch.toFinset := by
    rw [window_canonical hv.new_patch]; simp [V,mark,List.map_map,Function.comp_def]
  have check (g : MarkedVertex) (hg : g∈V) : g.Valid H := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    exact a.mark_valid owners hv shrinks dis p hp
  have sub : (v.patch.toFinset : Set Point) ⊆ U := fun p hp => upperVertices_subset _
    (mem_upperChain.mp (hv.new_patch ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_toFinset.mp hp))))
  have sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure v.patch.toFinset)) := by
    intro k hk j hj diff
    apply (dis hk hj diff).mono
    · exact fun _ hit => shrinks (upperClosure_mono sub hit)
    · exact fun _ hit => shrinks (upperClosure_mono sub hit)
  have result : a.array.1=UpperChain (discretize v.patch.toFinset H) := materialized_chain orig check sep
  refine ⟨result,fun x hr => result ▸ clipped_window_height hv.new_patch H hr,?_⟩
  have cost := Scan.visits_le (allCutSamples V)
  have num := samples_length V
  have len : V.length=v.patch.length := List.length_map ..
  have three := a.candidates_length
  have mul := Nat.mul_le_mul_right V.length (show a.candidates.length+5 ≤ 8 by omega)
  have var := v.patch_length
  change (a.candidates.length+5)*V.length+(Scan.build (allCutSamples V)).2 ≤ _
  omega

end DCH.Merger.SpliceView
