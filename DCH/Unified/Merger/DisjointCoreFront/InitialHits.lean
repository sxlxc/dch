module
public import DCH.Unified.Merger.DisjointCore.WriteHits
public import DCH.Unified.Merger.DisjointCoreFront.SelectedCapacity
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.HitCapacity
open DCH.Merger DisjointCore
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut}

abbrev pack := hitArray

theorem pack_exact {xs : List ℕ} (size : xs.length ≤ 4) :
    (List.ofFn (pack xs)).filterMap id = xs := by
  have aux (n : ℕ) (ys : List ℕ) (h : ys.length ≤ n) :
      (List.ofFn (fun i : Fin n => ys[i.val]?)).filterMap id = ys := by
    induction n generalizing ys with
    | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]
    | succ n ih =>
      rw [List.ofFn_succ,List.filterMap_cons]
      cases ys with
      | nil => simp
      | cons a ys => simpa using ih ys (by simpa using h)
  exact aux 4 xs size

/-- Each occurrence has its own address. Coincident addresses are retained
with multiplicity, so the proof also covers a site hit at both ends. -/
def addresses (Q : Finset (PointCertificate S T G)) (P : Point → Prop)
    (left right : PointCertificate S T G → ℕ) :=
  ((Q.filter fun c => P c.left).toList.map left) ++
  ((Q.filter fun c => P c.right).toList.map right)

theorem edge_slots (e : SupportedEdge (clippedRegion (upperClosure T) G))
    (Q : Finset (PointCertificate S T G))
    (apart : (↑Q : Set (PointCertificate S T G)).PairwiseDisjoint PointCertificate.interval)
    (left right : PointCertificate S T G → ℕ) :
    let xs := addresses Q (· ∈ segment ℝ e.a e.b) left right
    xs.length ≤ 4 ∧ (List.ofFn (pack xs)).filterMap id = xs := by
  intro xs
  have h : xs.length ≤ 4 := by
    simpa only [xs,addresses,List.length_append,List.length_map,Finset.length_toList] using
      atMostFourRayHits e Q apart
  exact ⟨h,pack_exact h⟩

theorem wall_slots (x : ℝ) (Q : Finset (PointCertificate S T G))
    (apart : (↑Q : Set (PointCertificate S T G)).PairwiseDisjoint PointCertificate.interval)
    (left right : PointCertificate S T G → ℕ) :
    let xs := addresses Q (fun p => p.1 = x) left right
    xs.length ≤ 2 ∧ (List.ofFn (pack xs)).filterMap id = xs := by
  intro xs
  have h : xs.length ≤ 2 := by
    simpa only [xs,addresses,List.length_append,List.length_map,Finset.length_toList] using
      verticalRayHits Q apart x
  exact ⟨h,pack_exact (by omega)⟩

theorem initial_slots {A B : List Point} {chain : A = UpperChain A.toFinset}
    {d : Seeding.Directional A B chain} (ok : d.Correct)
    (e : SupportedEdge (clippedRegion (upperClosure B.toFinset) d.out.cuts.toFinset))
    (left right : PointCertificate A.toFinset B.toFinset d.out.cuts.toFinset → ℕ) :
    let xs := addresses d.certs.toFinset (· ∈ segment ℝ e.a e.b) left right
    xs.length ≤ 4 ∧ (List.ofFn (pack xs)).filterMap id = xs :=
  edge_slots e _ ok.maximal.1 left right

end DCH.Unified.Merger.DisjointCoreFront.HitCapacity
