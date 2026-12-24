module

public import DCH.Merger.Machine.ReplaceCrossBoundary

/-! The new public and guard maps agree on every key of the old
certificate. Transport the directory stamps and markers along this
agreement without writing to the old rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
  {a b : SiteEnd S T G} {w : Sites table a b} {q : Point}

def guardOf (side : Bool) (selected : Point→ℕ) (pairs : Point→OwnerPair) : SiteKey→ℕ
  | .inl p => selected p
  | .inr q => (pairs q).cell side

variable {h : Storage} {P : Set ℕ} {pairs newer : Point→OwnerPair}
  {keys : List SiteKey} {xs : List SiteRow} {selected : Point→ℕ} {side : Bool}

theorem Marks.rekey (marks : Marks h P (publicEvent pairs) keys xs)
    (eq : ∀key∈keys,∀q∈crossingOf key,newer q=pairs q) :
    Marks h P (publicEvent newer) keys xs := by
  induction marks with
  | nil => exact .nil
  | @cons key row keys xs mark _ ih =>
    have same := eq key List.mem_cons_self
    refine .cons ⟨mark.sitePrivate,?_,?_,?_⟩ (ih (fun k m => eq k (.tail _ m)))
    · rw [mark.publicId]
      cases key with
      | inl => rfl
      | inr q => simp only [crossingWord,crossingOf,Option.map_some,publicEvent,same q rfl]
    · intro q mq
      simpa only [publicEvent,same q mq] using mark.crossing q mq
    · intro q mq
      simpa only [publicEvent,same q mq] using mark.next q mq

theorem MarkedSites.rekey {faces start D loc room}
    (r : MarkedSites h faces (publicEvent pairs) (guardOf side selected pairs) w start xs P D loc room side)
    (eq : ∀q∈crossingPoints w,newer q=pairs q) :
    MarkedSites h faces (publicEvent newer) (guardOf side selected newer) w start xs P D loc room side := by
  have names : (a::w.records).map (fun z => guardOf side selected newer (ownerKey z))=
      (a::w.records).map (fun z => guardOf side selected pairs (ownerKey z)) := by
    apply List.map_congr_left
    intro z mz
    cases z with
    | selected => rfl
    | equality g =>
      have hit : g.point∈crossingPoints w := List.mem_filterMap.mpr ⟨_,mz,rfl⟩
      simp only [ownerKey,guardOf,eq _ hit]
  let t := r.resident
  refine ⟨⟨t.image,⟨?_,t.directory.initial,t.directory.links⟩,t.unique,t.data,t.incidence⟩,r.header,r.marks.rekey ?_⟩
  · rw [names]
    exact t.directory.names
  · intro key m q mq
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact eq q (List.mem_filterMap.mpr ⟨z,.tail _ mz,mq⟩)

theorem guards_nodup {owner : SiteKey→ℕ}
    (uniq : ∀x∈a::w.records,∀y∈a::w.records,owner (ownerKey x)=owner (ownerKey y) → x.point.1=y.point.1) :
    ((a::w.records).map (fun z => owner (ownerKey z))).Nodup := by
  have strict : (a::w.records).Pairwise (fun x y => x.point.1<y.point.1) := by
    clear uniq
    induction w with
    | done => exact List.pairwise_singleton _ _
    | @step a v b z rest ih =>
      refine List.Pairwise.cons (fun y m => ?_) ih
      rcases List.mem_cons.mp m with rfl|my
      · exact z.width
      · exact z.width.trans (rest.record_range y my).1
  change (List.map _ _).Pairwise (·≠·)
  apply List.pairwise_map.mpr
  exact strict.imp_of_mem (fun mx my lt => fun e => lt.ne (uniq _ mx _ my e))

end DCH.Merger.Physical.PaperReplace.EqualityIndex
