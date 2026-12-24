module

public import DCH.Merger.Opening
import Mathlib.Tactic

/-! Initial shortcut construction for the ordinary finite crossings. The
input consists solely of the two sorted upper chains. Crossing intervals,
selected-ray records and shortening chords are all computed from them. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set MarkerGap
open scoped Classical

theorem neighbors_length {α : Type*} (xs : List α) : (neighbors xs).length ≤ xs.length := by
  induction xs using neighbors.induct with
  | case1 a b bs ih => simpa only [neighbors,List.length_cons,Nat.add_le_add_iff_right] using ih
  | case2 x h => cases x with
                 | nil => simp [neighbors]
                 | cons a xs => cases xs <;> simp_all [neighbors]

def finiteBands (A B : List Point) : List ColumnBand :=
  ((neighbors (meetings A B)).filter (fun z => decide (Opens z.1 z.2))).map (fun z => (z.1.c.hi,z.2.c.lo))

theorem mem_finiteBands {A B : List Point} {g : ColumnBand} : g ∈ finiteBands A B ↔
    ∃ m n, (m,n) ∈ neighbors (meetings A B) ∧ Opens m n ∧ g = (m.c.hi,n.c.lo) := by
  simp [finiteBands]
  grind

theorem band_order {L : List RoofContact} (ordered : L.Pairwise ClosedBefore)
    (width : ∀ c ∈ L, c.c.lo ≤ c.c.hi) :
    (neighbors L).Pairwise (fun p q => p.2.c.lo ≤ q.1.c.hi) := by
  induction L using neighbors.induct with
  | case1 a b bs ih =>
    obtain ⟨_,tail⟩ := List.pairwise_cons.mp ordered
    refine List.pairwise_cons.mpr ⟨?_,ih tail (fun c hc => width _ (.tail _ hc))⟩
    rintro ⟨c,d⟩ h
    obtain ⟨l,r,seq⟩ := neighbors_split h
    have cm : c ∈ b::bs := seq ▸ List.mem_append_right _ List.mem_cons_self
    rcases List.mem_cons.mp cm with rfl | cm
    · exact width _ (.tail _ List.mem_cons_self)
    obtain ⟨before,_⟩ := List.pairwise_cons.mp tail
    exact (width b (.tail _ List.mem_cons_self)).trans ((before c cm).trans (width c (.tail _ (.tail _ cm))))
  | case2 x h => cases x with
                 | nil => simp [neighbors]
                 | cons a xs => cases xs <;> simp_all [neighbors]

theorem finiteBands_order {S T : Finset Point} :
    (finiteBands (UpperChain S) (UpperChain T)).Pairwise (fun p q => p.2 ≤ q.1) := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.filter
  exact band_order (meetings_ordered (upperChain_increasing S) (upperChain_increasing T))
    (fun _ h => (intersect_bounds (record_info h).2.2).2.1)

theorem finiteBands_ordinary {S T : Finset Point} {g : ColumnBand}
    (h : g ∈ finiteBands (UpperChain S) (UpperChain T)) : Ordinary (S:=S) (T:=T) (H:=∅) g := by
  obtain ⟨m,n,mem,ok,rfl⟩ := mem_finiteBands.mp h
  exact opens_ordinary mem ok

structure Batch where
  bands : List ColumnBand
  selections : List Selected
  cuts : List Shortcut

/-- Counts equality-pair visits, materialization of meeting and band
records, candidate selection and both passes over the marker gaps. -/
def initialFinite (A B : List Point) : Option Batch × ℕ :=
  let bands := finiteBands A B
  let (records,k) := initializeSelected A B
  let setup := k+4*(sweep (edges A) (edges B)).length+2*(A.length+B.length)+1
  match records with
  | none => (none,setup)
  | some V =>
    let out := Merger.sweepShortcuts bands V B
    (some ⟨bands,V,out.1⟩,setup+out.2)

theorem initialFinite_correct {A B : List Point} (valid : (Inputs.mk A B).Legal) :
    ∃ out : Batch, (initialFinite A B).1 = some out ∧ (initialFinite A B).2 ≤ 40*(A.length+B.length)+1 ∧
      out.bands = finiteBands A B ∧
      (∃ Q : List (PointCertificate A.toFinset B.toFinset ∅),
        PointCertificate.Maximal Q.toFinset ∧ out.selections = Q.map Selected.ofCertificate) ∧
      (∀ k ∈ out.cuts, k.effective B.toFinset ∧ k.Local (upperClosure A.toFinset) (upperClosure B.toFinset)) ∧
      (out.cuts.toFinset : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure B.toFinset)) ∧
      ∀ m n, (m,n) ∈ neighbors (meetings A B) → Opens m n →
        let E := streakMarkers (m.point m.c.hi) (n.point n.c.lo)
          (out.selections.filter (inBand (m.c.hi,n.c.lo)))
        let R := clippedRegion (upperClosure B.toFinset) out.cuts.toFinset
        ∀ (ab bc cd de : SupportedEdge R), ab.b = bc.a → bc.b = cd.a → cd.b = de.a →
          bc.a ∈ ClippedChain B.toFinset out.cuts.toFinset → bc.b ∈ ClippedChain B.toFinset out.cuts.toFinset →
          cd.b ∈ ClippedChain B.toFinset out.cuts.toFinset → m.c.hi ≤ bc.a.1 → cd.b.1 ≤ n.c.lo →
          ∃ q ∈ E, q ∈ segment ℝ bc.a bc.b ∨ q ∈ segment ℝ cd.a cd.b := by
  let S := A.toFinset
  let T := B.toFinset
  have ha : A = UpperChain S := valid.1
  have hb : B = UpperChain T := valid.2
  obtain ⟨Q,maxim,sel,w,sort,len⟩ := initializeSelected_full valid
  let V := Q.map Selected.ofCertificate
  let F := finiteBands A B
  have order : F.Pairwise (fun p q => p.2 ≤ q.1) := by
    change (finiteBands A B).Pairwise _
    rw [ha,hb]
    exact finiteBands_order
  have regular (b : ColumnBand) (inF : b ∈ F) : Ordinary (S:=S) (T:=T) (H:=∅) b :=
    finiteBands_ordinary (S:=S) (T:=T) (ha ▸ hb ▸ inF)
  let cuts := sweepShortcuts F V B
  let out : Batch := ⟨F,V,cuts.1⟩
  have ex : (initialFinite A B).1 = some out := by simp [initialFinite,sel,out,cuts,V,F]
  have sizes := meetings_linear A B
  have vlength : V.length ≤ A.length := by simpa [V] using len
  have blength : F.length ≤ (meetings A B).length :=
    (List.length_map ..).le.trans ((List.length_filter_le ..).trans (neighbors_length _))
  have cost := sweepShortcuts_cost F V B
  have total : (initialFinite A B).2 ≤ 40*(A.length+B.length)+1 := by
    simp only [initialFinite,sel]
    change (initializeSelected A B).2 + 4*(sweep (edges A) (edges B)).length+
      2*(A.length+B.length)+1 + cuts.2 ≤ _
    change cuts.2 ≤ _ at cost
    omega
  obtain ⟨gs,fam,_,ord,_⟩ := sweepShortcuts_correct F Q maxim sort order regular
  change (sweepShortcuts F V (UpperChain T)).1.toFinset = _ at fam
  rw [←hb] at fam
  refine ⟨out,ex,total,rfl,⟨Q,maxim,rfl⟩,?_,?_,?_⟩
  · intro k hk
    exact family_local (M:=gs.toFinset) (fam ▸ List.mem_toFinset.mpr hk)
  · exact fam ▸ family_disjoint (disjoint_of_ordered ord)
  · intro m n pair ok
    obtain ⟨l,r,seq⟩ := neighbors_split pair
    have hm : m ∈ meetings (UpperChain S) (UpperChain T) := ha ▸ hb ▸ seq ▸ List.mem_append_right _ List.mem_cons_self
    have hn : n ∈ meetings (UpperChain S) (UpperChain T) := ha ▸ hb ▸ seq ▸ List.mem_append_right _ (.tail _ List.mem_cons_self)
    have mw := (intersect_bounds (record_info hm).2.2).2.1
    have nw := (intersect_bounds (record_info hn).2.2).2.1
    obtain ⟨a,aa⟩ := RoofContact.record hm ⟨mw,le_rfl⟩ ⟨ok.2.1,ok.2.2.1⟩
    obtain ⟨z,zz⟩ := RoofContact.record hn ⟨le_rfl,nw⟩ ⟨ok.2.2.2.2.1,ok.2.2.2.2.2.1⟩
    have equality := opens_ordinary (S:=S) (T:=T) (ha ▸ hb ▸ pair) ok
    obtain ⟨a',z',eq,_,inside⟩ := equality
    have ax : a.point.1 = m.c.hi := congrArg Prod.fst aa
    have zx : z.point.1 = n.c.lo := congrArg Prod.fst zz
    have intv : (SiteEnd.equality a).Inside (.equality z) := by
      intro v hv hin
      apply inside v hv
      change v.1 ∈ Icc a.point.1 z.point.1 at hin
      change v.1 ∈ Icc a'.point.1 z'.point.1
      have lEq : m.c.hi = a'.point.1 := congrArg Prod.fst eq
      have rEq : n.c.lo = z'.point.1 := congrArg Prod.snd eq
      rw [←lEq,←rEq]
      simpa [ax,zx] using hin
    have member : (a.point.1,z.point.1) ∈ F := by
      rw [ax,zx]
      exact mem_finiteBands.mpr ⟨m,n,pair,ok,rfl⟩
    have result := (sweep_spacing F Q maxim sort order regular a z member (ax ▸ zx ▸ ok.1) intv).2.2
    rw [aa,zz,←hb] at result
    exact result

end DCH.Merger.Overlay
