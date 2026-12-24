module

public import DCH.IntervalTree.ForcedReport
import Mathlib.Tactic

/-! No promotion requires a forced secondary deletion. For the actual
writes in an erasure patch the number of expensive removals is at most
the ledger's resurfacing list plus the two former neighbors. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Envelope Ledger Cslib.Algorithms.Lean Set Finset
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

theorem forced_erase_bound {g A h} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point g A s) (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool)
    (bs : Finset (Finset Point)) (part : ∀ B,Maintained.Partition B h) (pub : Published s A tag (catalogs (catalogsOf bs part)))
    (S : Finset Point) (member : S ∈ bs) (p : Point) (gone : List ℕ) (rs : List Payload)
    (old : ∀ i ∈ gone,i ∈ pool) (new_ : ∀ r ∈ rs, ∀ a ∈ r.arcs, tag a.point ∈ pool)
    (geo : ∀ r ∈ rs,r.Good (S.erase p)) (simple : (reportHandles tag rs).Nodup)
    (lines : ∀ r ∈ rs, ∀ a ∈ r.arcs, a.point ∈ UpperChain (S.erase p)) :
    let w := population bs tag s A
    (tested hp point tag g s gone rs).length ≤ (resurfacingMoves S w.retained p w.span).length+2 := by
  let w := population bs tag s A
  let moves := resurfacingMoves S w.retained p w.span
  let visible := (vertexFinset S).filter (fun q => q≠p ∧ ¬activity (S.erase p) q⊆w.span q)
  let fs := tested hp point tag g s gone rs
  have ⟨nd,reason⟩ := traced_failures hg hp point tag s v pool scope inj gone rs old new_ _ geo simple
  have fits (q) (hq : q ∈ vertexFinset S) : activity S q⊆w.span q :=
    (vertex_pledge pub member (mem_upperChain.mpr (mem_vertexFinset.mp hq))).le
  have sub : fs.toFinset ⊆ (visible ∪ moves.toFinset).image tag := by
    intro i hi
    have ⟨r,hr,a,ha,idEq,kept,bad⟩ := reason i (List.mem_toFinset.mp hi)
    have inside := lines r hr a ha
    have live : a.point ∈ w.retained := mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,member,mem_of_mem_erase (upperVertices_subset _ (mem_upperChain.mp inside))⟩,idEq ▸ kept⟩
    have test := erase_charge S p a.point w.retained w.span live inside (by change ¬activity (S.erase p) a.point⊆pledge s A (tag a.point); rwa [idEq])
    exact mem_image.mpr ⟨a.point,mem_union.mpr (test.imp_right List.mem_toFinset.mpr),idEq⟩
  have two : visible.card≤2 := visible_move_count S p _ fits
  have bounded := (Finset.card_le_card sub).trans (card_image_le.trans (card_union_le ..))
  have m := List.toFinset_card_le moves
  rw [show fs.toFinset.card=fs.length from List.toFinset_card_of_nodup nd] at bounded
  change fs.length≤moves.length+2; omega

theorem forced_join_zero {g A h} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ)
    (s : Mutable H) (v : Sound hp point g A s) (pool : Finset ℕ) (scope : s.Within pool) (inj : Set.InjOn point pool)
    (bs : Finset (Finset Point)) (part : ∀ B,Maintained.Partition B h) (pub : Published s A tag (catalogs (catalogsOf bs part)))
    (chosen : Finset (Finset Point)) (sub : chosen⊆bs) (gone : List ℕ) (rs : List Payload)
    (old : ∀ i ∈ gone,i ∈ pool) (new_ : ∀ r ∈ rs, ∀ a ∈ r.arcs, tag a.point ∈ pool)
    (geo : ∀ r ∈ rs,r.Good (chosen.biUnion id)) (simple : (reportHandles tag rs).Nodup)
    (lines : ∀ r ∈ rs, ∀ a ∈ r.arcs, a.point ∈ UpperChain (chosen.biUnion id)) :
    tested hp point tag g s gone rs=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨r,hr,a,ha,idEq,_,bad⟩ := (traced_failures hg hp point tag s v pool scope inj gone rs old new_ _ geo simple).2 i hi
  have newVertex := mem_upperChain.mp (lines r hr a ha)
  obtain ⟨B,hB,inB⟩ := mem_biUnion.mp (upperVertices_subset _ newVertex)
  have subset : B⊆chosen.biUnion id := fun p hp => mem_biUnion.mpr ⟨B,hB,hp⟩
  have previous := Merger.upperVertex_persists (upperClosure_mono (show (↑B : Set Point)⊆chosen.biUnion id from subset)) newVertex inB
  have equal := vertex_pledge pub (sub hB) (mem_upperChain.mpr previous)
  exact bad (idEq ▸ (activity_antitone subset a.point).trans equal.le)

end DCH.IntervalTree.Maintenance
