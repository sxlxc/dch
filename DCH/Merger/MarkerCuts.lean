module

public import DCH.Merger.GapFamily
import Mathlib.Tactic

/-! # Choosing new shortcuts between certificate markers

The ordered run of original vertices in an open marker gap yields a cutting
line precisely when it contains a vertex strictly between its two ends.
-/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

structure MarkerGap (S T : Finset Point) (H : Finset Shortcut) where
  lo : Point
  hi : Point
  witness : SlabWitness S T H lo hi

namespace MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut}

def slab (m : MarkerGap S T H) : Set ℝ := Ioo m.lo.1 m.hi.1

def vertices (m : MarkerGap S T H) :=
  (UpperChain T).filter fun p => decide (p.1 ∈ m.slab)

@[simp] theorem mem_vertices {m : MarkerGap S T H} {p : Point} :
    p ∈ m.vertices ↔ p ∈ upperVertices T ∧ p.1 ∈ m.slab := by
  simp [vertices,mem_upperChain]

def cutRun : List Point → Option Shortcut
  | a :: _ :: c :: rest =>
    let z := (c::rest).getLast (by simp)
    if h : a.1 < z.1 then some ⟨a,z,h⟩ else none
  | _ => none

structure Defines (L : List Point) (k : Shortcut) : Prop where
  left : k.left ∈ L
  right : k.right ∈ L
  middle : ∃ b ∈ L, b.1 ∈ Ioo k.left.1 k.right.1
  bounds : ∀ p ∈ L, p.1 ∈ Icc k.left.1 k.right.1

theorem cutRun_bounds (L : List Point) (order : L.Pairwise (fun a b => a.1 < b.1)) :
    match cutRun L with
    | none => L.length ≤ 2
    | some h => Defines L h := by
  cases L with
  | nil => simp [cutRun]
  | cons a L =>
    cases L with
    | nil => simp [cutRun]
    | cons b L =>
      cases L with
      | nil => simp [cutRun]
      | cons c L =>
        let z := (c::L).getLast (by simp)
        have hz : z ∈ c::L := List.getLast_mem _
        have hbz := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 z hz
        have hab := (List.pairwise_cons.mp order).1 b (by simp)
        have haz := hab.trans hbz
        let k : Shortcut := ⟨a,z,haz⟩
        have hcut : cutRun (a::b::c::L) = some k := by simp [cutRun,k,z,haz]
        rw [hcut]
        refine ⟨by simp [k],by simpa [k] using (List.mem_cons_of_mem a (List.mem_cons_of_mem b hz)),
          ⟨b,by simp,hab,hbz⟩,?_⟩
        intro p hin
        rcases List.mem_cons.mp hin with rfl | hin
        · exact ⟨le_rfl,haz.le⟩
        have low := ((List.pairwise_cons.mp order).1 p hin).le
        rcases List.mem_cons.mp hin with rfl | hin
        · exact ⟨low,hbz.le⟩
        have hzmax : (c::L).Pairwise (fun x y => x.1 ≤ y.1) :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).2.imp (fun h => h.le)
        exact ⟨low,hzmax.rel_getLast_of_rel_getLast_getLast hin le_rfl⟩

/-- Correctness of the local scan applies equally to a run supplied by fingers
and to the specification using the whole outer chain. -/
theorem cutRun_spec (m : MarkerGap S T H) (L : List Point)
    (order : L.Pairwise (fun a b => a.1 < b.1))
    (domain : ∀ p, p ∈ L ↔ p ∈ upperVertices T ∧ p.1 ∈ m.slab) :
    match cutRun L with
    | none => L.length ≤ 2
    | some h => ∃ g : GapCut S T H, g.lo = m.lo ∧ g.hi = m.hi ∧ g.cut = h := by
  have valid := cutRun_bounds L order
  cases eq : cutRun L with
  | none => rwa [eq] at valid
  | some k =>
    rw [eq] at valid
    have left := (domain _).mp valid.left
    have right := (domain _).mp valid.right
    obtain ⟨b,hb,hx⟩ := valid.middle
    exact ⟨⟨m.lo,m.hi,m.witness,k,left.1,right.1,left.2.1,right.2.2,
      ⟨b,((domain _).mp hb).1,hx⟩,fun p hp hx => valid.bounds p ((domain p).mpr ⟨hp,hx⟩)⟩,rfl,rfl,rfl⟩

def newCut (m : MarkerGap S T H) := cutRun m.vertices

private theorem newCut_spec (m : MarkerGap S T H) :
    match m.newCut with
    | none => m.vertices.length ≤ 2
    | some h => ∃ g : GapCut S T H, g.lo = m.lo ∧ g.hi = m.hi ∧ g.cut = h :=
  cutRun_spec m _ ((upperChain_increasing T).filter _) (fun _ => mem_vertices)

def family (M : Finset (MarkerGap S T H)) : Finset Shortcut :=
  M.biUnion fun m => m.newCut.toFinset

theorem family_mem {M : Finset (MarkerGap S T H)} {h : Shortcut} :
    h ∈ family M ↔ ∃ m ∈ M, m.newCut = some h := by
  simp [family]

theorem family_certified {M : Finset (MarkerGap S T H)} {h : Shortcut} (hm : h ∈ family M) :
    ∃ m ∈ M, ∃ g : GapCut S T H, g.lo = m.lo ∧ g.hi = m.hi ∧ g.cut = h := by
  obtain ⟨m,hm,eq⟩ := family_mem.mp hm
  have valid := newCut_spec m
  rw [eq] at valid
  exact ⟨m,hm,valid⟩

theorem family_local {M : Finset (MarkerGap S T H)} {h : Shortcut} (hm : h ∈ family M) :
    h.effective T ∧ h.Local (upperClosure S) (upperClosure T) := by
  obtain ⟨_,_,g,_,_,rfl⟩ := family_certified hm
  exact ⟨g.cut_effective,g.cut.in_certified_slab g.witness g.leftVertex g.rightVertex g.start g.finish⟩

theorem family_disjoint {M : Finset (MarkerGap S T H)}
    (ordered : (M : Set (MarkerGap S T H)).PairwiseDisjoint slab) :
    (family M : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)) := by
  intro h hh k hk ne
  obtain ⟨m,hm,e⟩ := family_mem.mp hh
  obtain ⟨n,hn,f⟩ := family_mem.mp hk
  have a := newCut_spec m
  have b := newCut_spec n
  rw [e] at a
  rw [f] at b
  obtain ⟨g,g₁,g₂,rfl⟩ := a
  obtain ⟨j,j₁,j₂,rfl⟩ := b
  apply (ordered hm hn (fun eq => ne (Option.some.inj (e.symm.trans (eq ▸ f))))).mono
  · simpa [slab,GapCut.slab,g₁,g₂] using g.cut_inside
  · simpa [slab,GapCut.slab,j₁,j₂] using j.cut_inside

/-- The final clipped gap contains at most two original vertices, including
the case in which the scan emits no cut. -/
theorem family_sparse {M : Finset (MarkerGap S T H)} {m : MarkerGap S T H} (hm : m ∈ M) :
    (m.vertices.filter fun p => decide (p ∈ clippedRegion (upperClosure T) (family M))).length ≤ 2 := by
  have h := newCut_spec m
  cases eq : m.newCut with
  | none =>
    rw [eq] at h
    exact (List.length_filter_le ..).trans h
  | some k =>
    rw [eq] at h
    obtain ⟨g,gl,gr,rfl⟩ := h
    let L := m.vertices.filter fun p => decide (p ∈ clippedRegion (upperClosure T) (family M))
    have hk : g.cut ∈ family M := family_mem.mpr ⟨m,hm,eq⟩
    have ends : L.toFinset ⊆ {g.cut.left,g.cut.right} := by
      intro p hp
      obtain ⟨hv,hr⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
      obtain ⟨hp,hx⟩ := mem_vertices.mp hv
      rw [decide_eq_true_eq] at hr
      have hc := (mem_clippedRegion.mp hr).2 g.cut hk
      have survive : p ∈ clippedRegion (upperClosure T) {g.cut} :=
        mem_clippedRegion.mpr ⟨hp.1,by simpa using hc⟩
      have band := g.extremes p hp (by simpa [gl,gr,slab] using hx)
      by_cases el : p.1 = g.cut.left.1
      · simp [upperVertex_x_injective hp g.leftVertex el]
      · have er : p.1 = g.cut.right.1 := band.2.antisymm (le_of_not_gt (fun lt =>
          (g.cut.cut_vertices g.leftVertex g.rightVertex hp).mpr
            ⟨lt_of_le_of_ne band.1 (Ne.symm el),lt⟩ survive))
        simp [upperVertex_x_injective hp g.rightVertex er]
    have orig : (UpperChain T).Nodup := (upperChain_increasing T).imp (fun h he => h.ne (congrArg Prod.fst he))
    have nd : L.Nodup := (orig.filter _).filter _
    have bd := Finset.card_le_card ends
    have sz := Finset.card_insert_le g.cut.left {g.cut.right}
    rw [List.toFinset_card_of_nodup nd] at bd
    simp only [Finset.card_singleton] at sz
    exact bd.trans sz

end MarkerGap
end DCH
