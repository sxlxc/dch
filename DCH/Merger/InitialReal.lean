module

public import DCH.Merger.RealStreaks
import Mathlib.Tactic

/-! Linear construction of the initial shortcuts on all streaks bounded
by real equality records. Each of the two end tests scans the inputs at
most a constant number of times. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set MarkerGap
open scoped Classical

def realBands (A B : List Point) : List ColumnBand :=
  ((neighbors (gates A B)).filter (fun (a,b) => decide (a.point.1 < b.point.1) && a.opens)).map
    (fun (a,b) => (a.point.1,b.point.1))

theorem mem_realBands {A B : List Point} {g : ColumnBand} : g ∈ realBands A B ↔
    ∃ a b, (a,b) ∈ neighbors (gates A B) ∧ a.point.1 < b.point.1 ∧ a.opens=true ∧ g=(a.point.1,b.point.1) := by
  simp [realBands]
  grind

theorem realBands_spec {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) (g : ColumnBand) :
    g ∈ realBands (UpperChain S) (UpperChain T) ↔ ∃ a b, (a,b) ∈ neighbors (gates (UpperChain S) (UpperChain T)) ∧
      a.point.1 < b.point.1 ∧ BetweenRoofs (UpperChain S) (UpperChain T) a b ∧ g=(a.point.1,b.point.1) := by
  rw [mem_realBands]
  exact exists_congr fun a => exists_congr fun b => by
    constructor <;> rintro ⟨h,w,p,eq⟩
    · exact ⟨h,w,(gate_polarity gp dis h w).mp p,eq⟩
    · exact ⟨h,w,(gate_polarity gp dis h w).mpr p,eq⟩

theorem realBands_order {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) :
    (realBands (UpperChain S) (UpperChain T)).Pairwise (fun p q => p.2 ≤ q.1) := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.filter
  generalize seq : gates (UpperChain S) (UpperChain T) = L
  have order := seq ▸ gates_order gp dis
  clear seq
  induction L using neighbors.induct with
  | case1 a b bs ih =>
    obtain ⟨_,tail⟩ := List.pairwise_cons.mp order
    refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
    rintro ⟨c,d⟩ h
    obtain ⟨l,r,seq⟩ := neighbors_split h
    have cm : c ∈ b::bs := seq ▸ List.mem_append_right _ List.mem_cons_self
    rcases List.mem_cons.mp cm with rfl|cm
    · exact le_rfl
    · exact (List.pairwise_cons.mp tail).1 _ cm
  | case2 L h => cases L with
                 | nil => simp [neighbors]
                 | cons a xs => cases xs <;> simp_all [neighbors]

theorem gates_length (A B : List Point) : (gates A B).length ≤ (meetings A B).length+2 := by
  have single (d : Bool) : (sideGate A B d).length ≤ 1 := by unfold sideGate; cases sideHit A B d <;> simp
  simp only [gates,List.length_append,List.length_map]
  have := single true
  have := single false
  omega

def initialReal (A B : List Point) : Option Batch × ℕ :=
  let bands := realBands A B
  let (records,k) := initializeSelected A B
  let setup := k+4*(sweep (edges A) (edges B)).length+12*(A.length+B.length)+12
  match records with
  | none => (none,setup)
  | some V =>
    let out := Merger.sweepShortcuts bands V B
    (some ⟨bands,V,out.1⟩,setup+out.2)

theorem initialReal_correct {A B : List Point} (valid : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point)) (dis : Disjoint A.toFinset B.toFinset) :
    ∃ out : Batch, (initialReal A B).1=some out ∧ (initialReal A B).2 ≤ 50*(A.length+B.length)+36 ∧
      out.bands=realBands A B ∧ (∃ Q : List (PointCertificate A.toFinset B.toFinset ∅),
        PointCertificate.Maximal Q.toFinset ∧ out.selections=Q.map Selected.ofCertificate) ∧
      (∀ k ∈ out.cuts, k.effective B.toFinset ∧ k.Local (upperClosure A.toFinset) (upperClosure B.toFinset)) ∧
      (out.cuts.toFinset : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure B.toFinset)) ∧
      ∀ a b, (a,b) ∈ neighbors (gates A B) → a.point.1 < b.point.1 → BetweenRoofs A B a b →
        let E := streakMarkers a.point b.point (out.selections.filter (inBand (a.point.1,b.point.1)))
        let R := clippedRegion (upperClosure B.toFinset) out.cuts.toFinset
        ∀ (ab bc cd de : SupportedEdge R), ab.b=bc.a → bc.b=cd.a → cd.b=de.a →
          bc.a ∈ ClippedChain B.toFinset out.cuts.toFinset → bc.b ∈ ClippedChain B.toFinset out.cuts.toFinset →
          cd.b ∈ ClippedChain B.toFinset out.cuts.toFinset → a.point.1 ≤ bc.a.1 → cd.b.1 ≤ b.point.1 →
          ∃ q ∈ E, q ∈ segment ℝ bc.a bc.b ∨ q ∈ segment ℝ cd.a cd.b := by
  let S := A.toFinset
  let T := B.toFinset
  have ha : A = UpperChain S := valid.1
  have hb : B = UpperChain T := valid.2
  obtain ⟨Q,maxim,sel,w,sort,len⟩ := initializeSelected_full valid
  let V := Q.map Selected.ofCertificate
  let F := realBands A B
  have order : F.Pairwise (fun p q => p.2 ≤ q.1) := by
    change (realBands A B).Pairwise _
    rw [ha,hb]
    exact realBands_order gp dis
  have regular (b : ColumnBand) (inF : b ∈ F) : Ordinary (S:=S) (T:=T) (H:=∅) b := by
    obtain ⟨a,b,h,lt,op,rfl⟩ := mem_realBands.mp inF
    exact gate_ordinary gp dis (ha ▸ hb ▸ h) lt op
  let cuts := sweepShortcuts F V B
  let out : Batch := ⟨F,V,cuts.1⟩
  have ex : (initialReal A B).1=some out := by simp [initialReal,sel,out,cuts,V,F]
  have sizes := meetings_linear A B
  have vlength : V.length ≤ A.length := by simpa [V] using len
  have blength : F.length ≤ (gates A B).length :=
    (List.length_map ..).le.trans ((List.length_filter_le ..).trans (neighbors_length _))
  have gateBound := gates_length A B
  have cost := sweepShortcuts_cost F V B
  have total : (initialReal A B).2 ≤ 50*(A.length+B.length)+36 := by
    simp only [initialReal,sel]
    change (initializeSelected A B).2+4*(sweep (edges A) (edges B)).length+12*(A.length+B.length)+12+cuts.2 ≤ _
    change cuts.2 ≤ _ at cost
    omega
  obtain ⟨gs,fam,_,ord,_⟩ := sweepShortcuts_correct F Q maxim sort order regular
  change (sweepShortcuts F V (UpperChain T)).1.toFinset = _ at fam
  rw [←hb] at fam
  refine ⟨out,ex,total,rfl,⟨Q,maxim,rfl⟩,?_,?_,?_⟩
  · intro k hk
    exact family_local (M:=gs.toFinset) (fam ▸ List.mem_toFinset.mpr hk)
  · exact fam ▸ family_disjoint (disjoint_of_ordered ord)
  · intro a b pair lt good
    have pr : (a,b) ∈ neighbors (gates (UpperChain S) (UpperChain T)) := ha ▸ hb ▸ pair
    have op := (gate_polarity gp dis pr lt).mpr (ha ▸ hb ▸ good)
    have member : (a.point.1,b.point.1) ∈ F := mem_realBands.mpr ⟨a,b,pair,lt,op,rfl⟩
    obtain ⟨l,r,seq⟩ := neighbors_split pr
    obtain ⟨⟨e,ea⟩,_,_⟩ := gate_valid gp dis (g:=a) (seq ▸ List.mem_append_right _ List.mem_cons_self)
    obtain ⟨⟨f,fb⟩,_,_⟩ := gate_valid gp dis (g:=b) (seq ▸ List.mem_append_right _ (.tail _ List.mem_cons_self))
    obtain ⟨e',f',cols,_,inside⟩ := regular _ member
    have inner : (SiteEnd.equality e).Inside (.equality f) := by
      intro v hv h
      apply inside _ hv
      change v.1 ∈ Icc e'.point.1 f'.point.1
      change v.1 ∈ Icc e.point.1 f.point.1 at h
      have left : a.point.1=e'.point.1 := (Prod.mk.inj cols).1
      have right : b.point.1=f'.point.1 := (Prod.mk.inj cols).2
      rw [←left,←right]
      simpa only [ea,fb] using h
    have spacing := (sweep_spacing F Q maxim sort order regular e f (by simpa only [ea,fb] using member)
      (by simpa only [ea,fb] using lt) inner).2.2
    rw [ea,fb,←hb] at spacing
    exact spacing

end DCH.Merger.Overlay
