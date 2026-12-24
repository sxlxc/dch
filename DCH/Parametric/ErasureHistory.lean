module

public import DCH.Parametric.EraseWitness
public import DCH.Parametric.InsertionWitness
public import DCH.Parametric.ErasureStages

/-! Charge all actual failed relocation tests of a public deletion to
the ledger event for the exact pre-deletion block and to its two
neighbors. A final purge acts on the deleted ticket alone. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance IntervalTree.Ledger Finset
open scoped Classical

theorem place_twice {w : Population} {r t : Finset Point} {a b : Point→Set ℝ}
    (one : PopulationGeometry w (.place r a)) (two : PopulationGeometry (w.after (.place r a)) (.place t b)) :
    PopulationGeometry w (.place t b) := by
  intro B m p hidden
  obtain ⟨kept,wide⟩ := two B m p hidden
  have edge := mem_sdiff.mp hidden
  have prev := one B m p (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp edge.1).1,kept⟩,edge.2⟩)
  exact ⟨prev.1,prev.2.trans wide⟩

theorem hidden_erasure {V E h g hp point tag} {s : Mutable V} (old fresh : View h) (rest : List (View h))
    (p : Point) (live : p∈old.lines) (eq : fresh.lines=old.lines.erase p)
    (sep : separate (old::rest)) (same : fresh.payloads=old.payloads) (w : Population)
    (tr : Tracks (E:=E) (g:=g) hp point tag s (old::rest) w) :
    Tracks (g:=g) hp point tag s (fresh::rest) (w.after (.erase old.lines p)) := by
  obtain ⟨A,sound,pub,ok⟩ := tr
  refine ⟨A,sound,?_,⟨erase_blocks old fresh p live eq sep ok,?_,ok.spans⟩⟩
  · change Maintenance.Published s A tag (fresh.payloads++payloads rest);rw [same];exact pub
  · change w.retained.erase p=held ((family (fresh::rest)).biUnion id) tag s
    rw [ok.kept];change (held ((family (old::rest)).biUnion id) tag s).erase p=_
    rw [family_cover,family_cover,erase_covered live eq sep]
    ext x; simp only [held,mem_erase,mem_filter];tauto

namespace Dynamic
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

theorem erase_witness (s : Dynamic hs A hp point tag j) (i : Address) (c : Cell (epochHeight j))
    (lookup : s.outer.epoch.head.directory.cells i=some c) (alive : c.live=true) (big : 256≤j) (mon : Monotone D)
    (w : Population) (start : Tracked s w) :
    let z := s.outer.erase i c lookup alive big mon
    let out := (s.erase i c lookup alive big mon).ret
    let S := (s.outer.epoch.head.blocks.get c.slot).lines
    SecondaryCall.sumFails hp point tag j s.index (z.data.calls tag) ≤ (resurfacingMoves S w.retained c.line w.span).length+2 ∧
      ∃ keep spans, SpanLegal w [.erase S c.line,.place keep spans] ∧ Tracked out ((w.after (.erase S c.line)).after (.place keep spans)) := by
  let f := s.outer
  let z := f.erase i c lookup alive big mon
  let old := f.store.view f.valid c.slot
  let fresh := z.after.store.view z.after.valid c.slot
  let g := degree j
  let pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  have arity : 2≤g := Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1
  obtain ⟨rest,pre,post,live,same,window⟩ := erase_stages f i c lookup alive big mon
  have permSep {a b : List (View (rankBudget j))} (p : a.Perm b) : separate a ↔ separate b :=
    p.pairwise_iff (fun {_ _} e => Disjoint.symm e)
  have sep := (permSep pre).mp (frame_separate f)
  have sep' := (permSep post).mp (frame_separate z.after)
  let pool := f.epoch.lines.image tag
  have cv : covered (old::rest)=f.epoch.lines := by
    rw [←frame_covered f];ext p;simp only [mem_covered];exact exists_congr (fun v => and_congr_left (fun _ => pre.mem_iff.symm))
  have shrunk := erase_covered live same sep
  have admit (xs : List (View (rankBudget j))) (sub : covered xs⊆f.epoch.lines) : Admits point tag pool xs := by
    intro v m p hit;have t := sub (mem_covered.mpr ⟨_,m,hit⟩);exact ⟨s.tickets _ t,mem_image_of_mem _ t⟩
  have ad := admit (old::rest) cv.le
  have ad' := admit (fresh::rest) (shrunk.le.trans ((erase_subset ..).trans cv.le))
  have current : c.line∈f.epoch.lines := cv ▸ mem_covered.mpr ⟨old,List.mem_cons_self,live⟩
  have absent (p) (m : p∈covered (fresh::rest)) : tag p≠tag c.line := by
    obtain ⟨ne,prior⟩ := mem_erase.mp (shrunk ▸ m)
    exact fun eq => ne ((s.tickets _ (cv ▸ prior)).symm.trans ((congrArg point eq).trans (s.tickets _ current)))
  have st := s.staged.congr (fun _ => (pre.flatMap_right View.payloads).mem_iff)
  have tr := start.perm pre
  let sw := w.after (.erase old.lines c.line)
  have line := z.line
  change z.data.primary.point=c.line at line
  change EraseWindow old fresh z.data.patch at window
  cases ep : z.data.patch with
  | none =>
    rw [ep] at window; cases window with | hidden match_ =>
      have initial := hidden_erasure old fresh rest c.line live same sep match_ w tr
      obtain ⟨keep,spans,guard,tracked⟩ := discard_witness hp point tag s.index (fresh::rest) (tag c.line) absent sw initial
      refine ⟨?_,keep,spans,⟨trivial,guard,trivial⟩,?_⟩
      · change SecondaryCall.sumFails hp point tag j s.index (z.data.calls tag)≤_;rw [Removed.calls,ep];exact Nat.zero_le _
      · change Tracks (g:=g) hp point tag (applyRemoved hp point tag g s.index z.data).ret (z.after.store.views z.after.valid) _
        rw [applyRemoved,ep,line];exact tracked.perm post.symm
  | some pat =>
    rw [ep] at window; cases window with | visible pat left right before after_ =>
      let frame := (payloads rest++left)++right
      let oldRs := patchOld pat
      let made := patchNew pat
      have ordering (mid : List Payload) : ((left++mid++right)++payloads rest).Perm (frame++mid) := by
        have rotate := List.perm_append_comm (l₁:=left++mid++right) (l₂:=payloads rest)
        have flip := (List.perm_append_comm (l₁:=mid) (l₂:=right)).append_left (payloads rest++left)
        exact rotate.trans (by simpa only [frame,List.append_assoc] using flip)
      have prior : (payloads (old::rest)).Perm (frame++oldRs) := by change (old.payloads++payloads rest).Perm _;rw [before];exact ordering _
      have now : (payloads (fresh::rest)).Perm (frame++made) := by change (fresh.payloads++payloads rest).Perm _;rw [after_];exact ordering _
      have born (r) (m : r∈made) : r∈fresh.payloads := after_ ▸ List.mem_append_left _ (List.mem_append_right _ m)
      obtain ⟨cost,priorKeep,priorSpan,fits,tracked⟩ := patch_witness hp point tag s.index pos arity pool (ticket_inj s.tickets)
        old fresh rest c.line live same sep sep' ad ad' st frame oldRs made prior now born w tr
      let mid := (transact hp point tag g s.index (reportHandles tag oldRs) made).ret
      obtain ⟨keep,spans,guard,done⟩ := discard_witness hp point tag mid (fresh::rest) (tag c.line) absent _ tracked
      have ids : reportHandles tag oldRs=pat.retired.flatMap (fun c => c.points.map tag) := handles_reports ..
      refine ⟨?_,keep,spans,⟨trivial,place_twice fits guard,trivial⟩,?_⟩
      · change SecondaryCall.sumFails hp point tag j s.index (z.data.calls tag)≤_;rw [Removed.calls,ep]
        change (tested hp point tag g s.index (pat.retired.flatMap (fun c => c.points.map tag)) made).length+0≤_
        rw [←ids]
        rw [Nat.add_zero];exact cost
      · change Tracks (g:=g) hp point tag (applyRemoved hp point tag g s.index z.data).ret (z.after.store.views z.after.valid) _
        rw [applyRemoved,ep,line];change Tracks (g:=g) hp point tag (discard hp point (transact hp point tag g s.index _ made).ret _).ret _ _
        rw [←ids];exact done.perm post.symm

end Dynamic
end DCH.Parametric.Outer.Catalog
