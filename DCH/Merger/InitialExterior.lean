module

public import DCH.Merger.BandCollection
import Mathlib.Tactic

/-! A single initial scan on the final clipped chain for all bounded
real-crossing streaks and the two outer streaks with an interior inner tip. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Exterior
open Set Overlay MarkerGap
open scoped Classical
variable {S T : Finset Point}
local notation "C" => PointCertificate S T ∅
local notation "G" => MarkerGap S T ∅

theorem collection_length (A B : List Point) : (collection A B).length ≤ (meetings A B).length+4 := by
  have single (o : Option Span) : o.toList.length ≤ 1 := by cases o <;> simp
  have mid : (core (gates A B)).length ≤ (gates A B).length :=
    (List.length_map ..).le.trans ((List.length_filter_le ..).trans (neighbors_length _))
  have size := gates_length A B
  simp only [collection]
  split
  · exact (single _).trans (by omega)
  · simp only [List.length_append]
    have := single (endBand A B (gates A B) true)
    have := single (endBand A B (gates A B) false)
    omega

def buildShortcuts (A B : List Point) : Option Batch × ℕ :=
  let bands := (collection A B).map Span.cols
  let (records,k) := initializeSelected A B
  let setup := k+4*(sweep (edges A) (edges B)).length+24*(A.length+B.length)+24
  match records with
  | none => (none,setup)
  | some V =>
    let out := Merger.sweepShortcuts bands V B
    (some ⟨bands,V,out.1⟩,setup+out.2)

def Marks (S T : Finset Point) (V : List Selected) (q : Point) :=
  (q ∈ upperHull S ∧ q ∈ upperHull T) ∨ ∃ s ∈ V, q=s.left ∨ q=s.right

def Spaced (T : Finset Point) (K : Finset Shortcut) (l r : ℝ) (P : Point → Prop) :=
  ∀ (ab bc cd de : SupportedEdge (clippedRegion (upperClosure T) K)), ab.b=bc.a → bc.b=cd.a → cd.b=de.a →
    bc.a ∈ ClippedChain T K → bc.b ∈ ClippedChain T K → cd.b ∈ ClippedChain T K →
    l ≤ bc.a.1 → cd.b.1 ≤ r → ∃ q, P q ∧ (q ∈ segment ℝ bc.a bc.b ∨ q ∈ segment ℝ cd.a cd.b)

theorem collection_scan (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (Q : List C) (maxim : PointCertificate.Maximal Q.toFinset) (ord : Q.Pairwise (fun a b => a.origin.1<b.origin.1)) :
    let P := collection (UpperChain S) (UpperChain T)
    let V := Q.map Selected.ofCertificate
    let K := (sweepShortcuts (P.map Span.cols) V (UpperChain T)).1.toFinset
    (∀ k ∈ K, k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) ∧
    (K : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)) ∧
    ∀ p ∈ P, Spaced T K p.1.1 p.2.1 (Marks S T V) := by
  let P := collection (UpperChain S) (UpperChain T)
  let V := Q.map Selected.ofCertificate
  let F := P.map Span.cols
  let f (b : ColumnBand) := gapColumns b.1 b.2 (V.filter (inBand b))
  have ordered : F.Pairwise (fun p q => p.2 ≤ q.1) := List.pairwise_map.mpr (collection_order gp dis)
  have tiled (p : Span) (mem : p ∈ P) := collection_valid gp dis Q maxim ord mem
  have single (b : ColumnBand) (mem : b ∈ F) : ColumnTiling b.1 b.2 (f b) ∧ ∃ gs : List G, gs.map (fun g => (g.lo.1,g.hi.1))=f b := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact ⟨(tiled p hp).1.1,(tiled p hp).1.2.1⟩
  have eq := selectBands_eq F V ordered (fun b hb => (single b hb).1.range) (List.pairwise_map.mpr ord)
  obtain ⟨sorted,width,gs,coords⟩ := collect_gaps F f ordered single
  have gsOrd := List.pairwise_map.mp (coords ▸ sorted)
  have all_ := scan_correct gs gsOrd (fun m hm => width _ (coords ▸ List.mem_map_of_mem hm))
  rw [coords,←eq] at all_
  have cut : (sweepShortcuts F V (UpperChain T)).1.toFinset=family gs.toFinset := all_.1
  dsimp only
  change (∀ k ∈ (sweepShortcuts F V (UpperChain T)).1.toFinset, _) ∧ _ ∧ _
  rw [cut]
  have sep := disjoint_of_ordered gsOrd
  refine ⟨fun _ h => family_local h,family_disjoint sep,?_⟩
  intro p hp
  let v := V.filter (inBand p.cols)
  let E := streakMarkers p.1 p.2 v
  have ⟨info,ends⟩ := tiled p hp
  have ep := streakMarkers_ends p.1 p.2 v
  have sub (b : ColumnBand) (hb : b ∈ f p.cols) : b ∈ gs.map (fun m => (m.lo.1,m.hi.1)) :=
    coords ▸ List.mem_flatMap.mpr ⟨p.cols,List.mem_map_of_mem (f:=Span.cols) hp,hb⟩
  have cover := info.1.covers E ep sub
  have marker (q : Point) (hq : q ∈ E) : q ∈ frontier (clippedRegion (upperClosure T) (family gs.toFinset)) := by
    have incident := (ep q.1).mp ⟨q,hq,rfl⟩
    obtain ⟨b,hb,ending⟩ := incident
    have out : AtEnd (F.flatMap f) q.1 := ⟨b,coords ▸ sub b hb,ending⟩
    have orig : q ∈ frontier (clippedRegion (upperClosure T) (∅ : Finset Shortcut)) := by
      simp only [E,streakMarkers,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset,List.mem_map,
        v,List.mem_filter,V] at hq
      rcases hq with ((rfl|rfl)|⟨_,⟨⟨c,_,rfl⟩,_⟩,rfl⟩)|⟨_,⟨⟨c,_,rfl⟩,_⟩,rfl⟩
      · simpa [clippedRegion] using info.2.2.1
      · simpa [clippedRegion] using info.2.2.2
      exacts [c.leftExit,c.rightExit]
    have front := frontier_at_marker (M:=gs.toFinset) orig (by
      intro m hm
      exact outside_gap sorted width out (coords ▸ List.mem_map_of_mem (f:=fun g : G => (g.lo.1,g.hi.1)) (List.mem_toFinset.mp hm)))
    simpa using front
  intro ab bc cd de e1 e2 e3 j1 j2 j3 low high
  obtain ⟨q,hq,hit⟩ := four_segments cover sep marker ab bc cd de e1 e2 e3 j1 j2 j3
    ⟨p.1,by simp [E,streakMarkers],low⟩ ⟨p.2,by simp [E,streakMarkers],high⟩
  refine ⟨q,?_,hit⟩
  have bt : bc.a.1 ≤ q.1 ∧ q.1 ≤ cd.b.1 := by
    rcases hit with h|h
    · have m := segment_column bc.ordered.le h
      exact ⟨m.1,m.2.trans ((congrArg Prod.fst e2).le.trans cd.ordered.le)⟩
    · have m := segment_column cd.ordered.le h
      exact ⟨(bc.ordered.le.trans (congrArg Prod.fst e2).le).trans m.1,m.2⟩
  simp only [E,streakMarkers,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset,List.mem_map,v,List.mem_filter] at hq
  rcases hq with ((eq|eq)|⟨s,⟨hs,_⟩,eq⟩)|⟨s,⟨hs,_⟩,eq⟩
  · rw [eq]
    rcases ends.1 with actual|tip
    · exact .inl actual
    · obtain ⟨_,min_⟩ := (endpoint_spec ..).mp tip
      obtain ⟨a,ha,al⟩ := (closure_iff_roof.mp ab.leftMem.1).1.1
      have bound := (min_ a (upperVertices_subset _ (mem_upperChain.mp ha))).trans al
      exact ((bound.trans_lt ab.ordered).not_ge ((congrArg Prod.fst e1).le.trans (eq ▸ bt.1))).elim
  · rw [eq]
    rcases ends.2 with actual|tip
    · exact .inl actual
    · obtain ⟨_,max_⟩ := (endpoint_spec ..).mp tip
      obtain ⟨a,ha,al⟩ := (closure_iff_roof.mp de.rightMem.1).1.2
      have bound := al.trans (max_ a (upperVertices_subset _ (mem_upperChain.mp ha)))
      exact ((de.ordered.trans_le bound).not_ge ((eq ▸ bt.2).trans (congrArg Prod.fst e3).le)).elim
  · exact .inr ⟨s,hs,.inl eq.symm⟩
  · exact .inr ⟨s,hs,.inr eq.symm⟩

theorem initialize_correct {A B : List Point} (legal : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point)) (dis : Disjoint A.toFinset B.toFinset) :
    ∃ out : Batch, (buildShortcuts A B).1=some out ∧ (buildShortcuts A B).2 ≤ 64*(A.length+B.length)+54 ∧
      out.bands=(collection A B).map Span.cols ∧ (∃ Q : List (PointCertificate A.toFinset B.toFinset ∅),
        PointCertificate.Maximal Q.toFinset ∧ out.selections=Q.map Selected.ofCertificate) ∧
      (∀ k ∈ out.cuts, k.effective B.toFinset ∧ k.Local (upperClosure A.toFinset) (upperClosure B.toFinset)) ∧
      (out.cuts.toFinset : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure B.toFinset)) ∧
      ∀ p ∈ collection A B, Spaced B.toFinset out.cuts.toFinset p.1.1 p.2.1 (Marks A.toFinset B.toFinset out.selections) := by
  let S := A.toFinset
  let T := B.toFinset
  have ha : A=UpperChain S := legal.1
  have hb : B=UpperChain T := legal.2
  obtain ⟨Q,maxim,selected,w,ord,len⟩ := initializeSelected_full legal
  let V := Q.map Selected.ofCertificate
  let F := (collection A B).map Span.cols
  let cuts := sweepShortcuts F V B
  let out : Batch := ⟨F,V,cuts.1⟩
  have ok := collection_scan gp dis Q maxim ord
  change (∀ k ∈ (sweepShortcuts _ _ (UpperChain T)).1.toFinset, _) ∧ _ ∧ _ at ok
  rw [←ha,←hb] at ok
  have ex : (buildShortcuts A B).1=some out := by simp [buildShortcuts,selected,out,cuts,F,V]
  have cost := sweepShortcuts_cost F V B
  have l : V.length ≤ A.length := by simpa [V] using len
  have f : F.length ≤ (meetings A B).length+4 := by simpa [F] using collection_length A B
  have vis := meetings_linear A B
  have total : (buildShortcuts A B).2 ≤ 64*(A.length+B.length)+54 := by
    simp only [buildShortcuts,selected]
    change (initializeSelected A B).2+4*(sweep (edges A) (edges B)).length+24*(A.length+B.length)+24+cuts.2 ≤ _
    change cuts.2 ≤ _ at cost
    omega
  exact ⟨out,ex,total,rfl,⟨Q,maxim,rfl⟩,fun k hk => ok.1 k (List.mem_toFinset.mpr hk),ok.2⟩

end DCH.Merger.Exterior
