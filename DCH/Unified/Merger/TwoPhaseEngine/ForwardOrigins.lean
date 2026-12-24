module
public import DCH.Unified.Merger.TwoPhaseEngine.GuardedEvents
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Historical PhysMergerStep Set Fusion ArchiveWindow
namespace Second
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {raw : List (SiteBand S T H)} {zs : List SiteData}

def marked (τ : Params) (zs : List SiteData) : Finset Point :=
  ((zs.flatMap fun z => [z.lo,z.hi]).filterMap fun d =>
    if d.kind = .established then some (d.vertex.eval τ) else none).toFinset

private theorem named {d : BoundRec} {a : SiteEnd S T H} {b : Bool}
    (ok : d.matches τ b a) {c : PointCertificate S T H} (m : c ∈ a.names) :
    d.kind = .established ∧ d.vertex.eval τ = c.origin := by
  cases a with
  | equality => cases m
  | selected =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨ok.1,ok.2.1⟩

private theorem find_row {a : SiteBand S T H} (rows : raw.Forall₂ (Plain τ) zs) (h : a ∈ raw) :
    ∃ z ∈ zs, Plain τ a z := by
  induction rows with
  | nil => cases h
  | cons current _ ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact ⟨_,List.mem_cons_self,current⟩
    obtain ⟨z,m,w⟩ := ih tail
    exact ⟨z,.tail _ m,w⟩

theorem marked_forward (models : ((interiorBands raw).filter isForward).Forall₂ (Plain τ) zs) :
    siteOrigins raw ⊆ marked τ zs := by
  rw [←fuse_origins]
  intro x m
  obtain ⟨p,q,c,mem,which,rfl⟩ := mem_siteOrigins.mp m
  have hit : SiteBand.ordinary (.normal p q) ∈ (interiorBands raw).filter isForward :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩
  obtain ⟨z,hz,_,lo,hi⟩ := find_row models hit
  apply List.mem_toFinset.mpr
  apply List.mem_filterMap.mpr
  rcases List.mem_append.mp which with l|r
  · obtain ⟨k,v⟩ := named lo l
    exact ⟨z.lo,List.mem_flatMap.mpr ⟨_,hz,List.mem_cons_self⟩,by simp [k,v]⟩
  obtain ⟨k,v⟩ := named hi r
  exact ⟨z.hi,List.mem_flatMap.mpr ⟨_,hz,by simp⟩,by simp [k,v]⟩

theorem origin_size (bs : List (SiteBand S T H)) : (siteOrigins bs).card ≤ 2*bs.length := by
  have count : (bs.flatMap SiteBand.names).length ≤ 2*bs.length := by
    induction bs with
    | nil => simp
    | cons a bs ih =>
      have bound : a.names.length ≤ 2 := by
        cases a with
        | reversed => exact Nat.zero_le _
        | ordinary a =>
          cases a with
          | inverted => exact Nat.zero_le _
          | normal p q => cases p <;> cases q <;> simp [SiteBand.names,SiteEnd.names]
      rw [List.flatMap_cons,List.length_append,List.length_cons];omega
  exact (List.toFinset_card_le _).trans (by rw [List.length_map];exact count)

end Second

end DCH.Unified.Merger.TwoPhaseEngine
