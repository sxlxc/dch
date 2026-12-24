module

public import DCH.Merger.InitialShortcuts
public import DCH.Merger.ClippedSite
import Mathlib.Tactic

/-! Materialize the initial clipped upper chain by a simultaneous forward
scan of the ordered input vertices and the chords emitted by the shortcut
initializer. The result is the actual strict upper chain, including its
extreme input vertices. No face enumeration or sorting is performed. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set MarkerGap
open scoped Classical

theorem readWhile_append {α : Type*} (f : α → Bool) (L : List α) :
    (readWhile f L).taken ++ (readWhile f L).rest=L := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : f a <;> simp [readWhile,h,ih]

theorem scan_cut_endpoints (G : List ColumnBand) (V : List Point) (sorted : V.Pairwise fun a b => a.1 < b.1) :
    let C := (MarkerGap.scan G V).1
    (∀ k ∈ C, k.left ∈ V ∧ k.right ∈ V) ∧ C.Pairwise (fun a b => a.right.1 < b.left.1) := by
  induction G generalizing V with
  | nil => simp [MarkerGap.scan]
  | cons lr G ih =>
    obtain ⟨l,r⟩ := lr
    let pre := readWhile (fun (p : Point) => decide (p.1≤l)) V
    let cut := readWhile (fun (p : Point) => decide (p.1<r)) pre.rest
    have first : pre.taken++pre.rest=V := readWhile_append ..
    have second : cut.taken++cut.rest=pre.rest := readWhile_append ..
    have remaining := (List.pairwise_append.mp (first ▸ sorted)).2.1
    obtain ⟨part,tail,cross⟩ := List.pairwise_append.mp (second ▸ remaining)
    obtain ⟨ends,ord⟩ := ih _ tail
    have back {v : Point} (mem : v ∈ cut.taken++cut.rest) : v ∈ V := first ▸ List.mem_append_right _ (second ▸ mem)
    have old k (hk : k ∈ (MarkerGap.scan G cut.rest).1) : k.left∈V ∧ k.right∈V :=
      ⟨back (List.mem_append_right _ (ends k hk).1),back (List.mem_append_right _ (ends k hk).2)⟩
    change (∀ k ∈ (cutRun cut.taken).toList ++ (MarkerGap.scan G cut.rest).1, _) ∧
      ((cutRun cut.taken).toList ++ (MarkerGap.scan G cut.rest).1).Pairwise _
    have shape := cutRun_bounds cut.taken part
    cases run : cutRun cut.taken with
    | none => simpa only [Option.toList_none,List.nil_append] using And.intro old ord
    | some k =>
      rw [run] at shape
      simp only [Option.toList_some,List.singleton_append,List.mem_cons,List.pairwise_cons]
      refine ⟨?_,fun z hz => cross k.right shape.right z.left (ends z hz).1,ord⟩
      rintro z (rfl|hz)
      · exact ⟨back (List.mem_append_left _ shape.left),back (List.mem_append_left _ shape.right)⟩
      · exact old _ hz

def applyVertexCuts : List Shortcut → List Point → List Point × ℕ
  | [],V => (V,0)
  | k::K,V =>
    let pre := readWhile (fun (p : Point) => decide (p.1≤k.left.1)) V
    let cut := readWhile (fun (p : Point) => decide (p.1<k.right.1)) pre.rest
    let tail := applyVertexCuts K cut.rest
    (pre.taken++tail.1,pre.visits+cut.visits+pre.taken.length+tail.2)

theorem applyVertexCuts_cost (K : List Shortcut) (V : List Point) :
    (applyVertexCuts K V).2 ≤ 2*V.length+2*K.length := by
  induction K generalizing V with
  | nil => simp [applyVertexCuts]
  | cons k K ih =>
    let pre := readWhile (fun (p : Point) => decide (p.1≤k.left.1)) V
    let cut := readWhile (fun (p : Point) => decide (p.1<k.right.1)) pre.rest
    have a : pre.taken.length+pre.rest.length=V.length ∧ pre.visits=pre.taken.length+1 := readWhile_cost ..
    have b : cut.taken.length+cut.rest.length=pre.rest.length ∧ cut.visits=cut.taken.length+1 := readWhile_cost ..
    have h := ih cut.rest
    change pre.visits+cut.visits+pre.taken.length+(applyVertexCuts K cut.rest).2 ≤ 2*V.length+2*(K.length+1)
    omega

theorem applyVertexCuts_spec (K : List Shortcut) (V : List Point)
    (ord : K.Pairwise fun a b => a.right.1 < b.left.1) (sort : V.Pairwise fun p q => p.1 < q.1) :
    ((applyVertexCuts K V).1).Sublist V ∧
    ∀ p, p ∈ (applyVertexCuts K V).1 ↔ p ∈ V ∧ ∀ k ∈ K, p.1 ∉ Ioo k.left.1 k.right.1 := by
  induction K generalizing V with
  | nil => simp [applyVertexCuts]
  | cons k K ih =>
    let pre := readWhile (fun (p : Point) => decide (p.1≤k.left.1)) V
    let cut := readWhile (fun (p : Point) => decide (p.1<k.right.1)) pre.rest
    have first : pre.taken++pre.rest=V := readWhile_append ..
    have second : cut.taken++cut.rest=pre.rest := readWhile_append ..
    have rest := (List.pairwise_append.mp (first ▸ sort)).2.1
    have skip := readWhile_spec (fun (p : Point) => decide (p.1≤k.left.1)) V sort (by simp; grind)
    have mid := readWhile_spec (fun (p : Point) => decide (p.1<k.right.1)) pre.rest rest (by simp; grind)
    change pre.taken= _ ∧ pre.rest= _ at skip
    change cut.taken= _ ∧ cut.rest= _ at mid
    obtain ⟨sub,spec⟩ := ih cut.rest (List.pairwise_cons.mp ord).2 ((List.pairwise_append.mp (second ▸ rest)).2.1)
    change (pre.taken ++ (applyVertexCuts K cut.rest).1).Sublist V ∧ _
    refine ⟨?_,?_⟩
    · rw [←first,←second]
      exact ((sub.trans (List.sublist_append_right ..)).append_left pre.taken)
    · intro p
      change p ∈ pre.taken++(applyVertexCuts K cut.rest).1 ↔ _
      rw [List.mem_append,spec,skip.1,mid.2,skip.2]
      simp only [List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not,not_lt,not_le,decide_eq_true_eq,List.mem_cons,
        Set.mem_Ioo]
      have sep := (List.pairwise_cons.mp ord).1
      constructor
      · rintro (⟨mem,le⟩|⟨⟨⟨mem,lt⟩,ge⟩,tail⟩)
        · refine ⟨mem,fun h hh => ?_⟩
          rcases hh with rfl|ho
          · exact fun w => w.1.not_ge le
          · exact fun w => (le.trans_lt (k.ordered.trans (sep h ho))).not_gt w.1
        · refine ⟨mem,fun h hh => ?_⟩
          rcases hh with rfl|ho
          · exact fun w => w.2.not_ge ge
          · exact tail h ho
      · rintro ⟨mem,excl⟩
        rcases le_or_gt p.1 k.left.1 with le|gt
        · exact .inl ⟨mem,le⟩
        · exact .inr ⟨⟨⟨mem,gt⟩,le_of_not_gt (fun bad => excl k (.inl rfl) ⟨gt,bad⟩)⟩,fun h hh => excl h (.inr hh)⟩

theorem applyVertexCuts_chain {T : Finset Point} (K : List Shortcut)
    (ord : K.Pairwise fun a b => a.right.1 < b.left.1)
    (ends : ∀ k ∈ K, k.left ∈ upperVertices T ∧ k.right ∈ upperVertices T)
    (dis : (K.toFinset : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T))) :
    (applyVertexCuts K (UpperChain T)).1=UpperChain (discretize T K.toFinset) := by
  obtain ⟨sub,mem⟩ := applyVertexCuts_spec K (UpperChain T) ord (upperChain_increasing T)
  have chain := clippedChain_of_vertex_cuts (T:=T) (H:=K.toFinset)
    (fun s hs => ends s (List.mem_toFinset.mp hs)) dis
  have eq (p : Point) : p ∈ (applyVertexCuts K (UpperChain T)).1 ↔ p ∈ UpperChain (discretize T K.toFinset) := by
    rw [mem,mem_upperChain,mem_upperChain]
    change _ ↔ p ∈ (upperClosure (discretize T K.toFinset)).extremePoints ℝ
    rw [discretize_exact]
    change _ ↔ p ∈ ClippedChain T K.toFinset
    rw [chain]
    constructor
    · rintro ⟨hv,ok⟩
      refine ⟨hv,mem_clippedRegion.mpr ⟨hv.1,?_⟩⟩
      intro k hk
      have hs := List.mem_toFinset.mp hk
      have good := ((k.cut_vertices (ends k hs).1 (ends k hs).2 hv).not).mpr (ok k hs)
      exact (mem_clippedRegion.mp (not_not.mp good)).2 k (by simp)
    · rintro ⟨hv,hp⟩
      refine ⟨hv,fun k hk => ?_⟩
      have one : p ∈ clippedRegion (upperClosure T) {k} := mem_clippedRegion.mpr ⟨hv.1,by
        simpa using (mem_clippedRegion.mp hp).2 k (List.mem_toFinset.mpr hk)⟩
      exact fun bad => (k.cut_vertices (ends k hk).1 (ends k hk).2 hv).mpr bad one
  have lhs := (upperChain_increasing T).sublist sub
  have rhs := upperChain_increasing (discretize T K.toFinset)
  have nd {L : List Point} (h : L.Pairwise (fun a b => a.1 < b.1)) : L.Nodup := h.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  exact (List.perm_ext_iff_of_nodup (nd lhs) (nd rhs) |>.mpr eq).eq_of_pairwise
    (fun _ _ _ _ a b => (a.asymm b).elim) lhs rhs

theorem initial_clipped_array {A B : List Point} (legal : (Inputs.mk A B).Legal) :
    ∃ out : Batch, (initialFinite A B).1=some out ∧
      (applyVertexCuts out.cuts B).1=UpperChain (discretize B.toFinset out.cuts.toFinset) ∧
      (initialFinite A B).2+(applyVertexCuts out.cuts B).2 ≤ 42*(A.length+B.length)+2*out.cuts.length+1 := by
  obtain ⟨out,done,cost,_,_,_,dis,_⟩ := initialFinite_correct legal
  have src : ∃ G : List ColumnBand, out.cuts=(MarkerGap.scan G B).1 := by
    cases res : initializeSelected A B with
    | mk op k =>
      cases op with
      | none => simp [initialFinite,res] at done
      | some V =>
        simp only [initialFinite,res,Option.some.injEq] at done
        exact ⟨(selectBands (finiteBands A B) V).1,done ▸ rfl⟩
  obtain ⟨G,eq⟩ := src
  have val : B=UpperChain B.toFinset := legal.2
  have sorted : B.Pairwise (fun a b => a.1 < b.1) := val.symm ▸ upperChain_increasing _
  obtain ⟨ends,ord⟩ := scan_cut_endpoints G B sorted
  rw [←eq] at ends ord
  have list (k : Shortcut) (h : k ∈ out.cuts) : k.left ∈ upperVertices B.toFinset ∧ k.right ∈ upperVertices B.toFinset := by
    obtain ⟨l,r⟩ := ends k h
    exact ⟨mem_upperChain.mp (val ▸ l),mem_upperChain.mp (val ▸ r)⟩
  have chain := applyVertexCuts_chain out.cuts ord list dis
  have work := applyVertexCuts_cost out.cuts B
  exact ⟨out,done,by rwa [←val] at chain,by omega⟩

end DCH.Merger.Overlay
