module

public import DCH.Merger.ReestablishComplete
public import DCH.Merger.Machine.BridgeReplacementBudget

/-! The two directional certificates returned by Reestablish supply the
selection invariant used to charge the bridge searches on the same edit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open Set Historical Overlay GuardIndex BridgeCode
open scoped Classical

/-- The stream is tied both to the actual cut traversal and to
the precise sublist that replaces the old archive window. -/
structure PhaseStream {S V T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
    {a b p q : SiteEnd S V G} {whole : Sites tab a b} {part : whole.Local p q}
    {first last : SiteEnd S T G} {forward : Sites tab first last} {n : ℕ}
    (patch : ArchivePatch part forward n) (arr : ColumnArray (UpperChain (discretize T G)))
    (phaseWork : ℕ) where
  raw : List (SiteBand S T G)
  length : raw.length=n
  initial : Updated T (discretize T G) G p
  pass : Pass (sharpWindows S (discretize T G)) part.live initial arr raw
  expenses : Expenses
  events : List (PhaseEvent S T G)
  account : Account _ pass expenses events
  searches : DispatchLog (sharpWindows S (discretize T G)) p.point.1 q.point.1 events
  tiling : SiteBand.Tiling (discretize T G) p.point.1 q.point.1 raw
  margins : BandMargins S T G
  closed : patch.window.live.bands=margins.close raw
  leftSource : margins.Left patch.old.left
  rightSource : margins.Right patch.old.right
  span : patch.low.point.1<patch.high.point.1
  firstWork : let view := arr.splitSites part.live.cuts
              view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+
                SplitArray.potential view.last.keys.size+expenses.rounds+expenses.visits+expenses.rayWork≤phaseWork
  paid : raw.length≤phaseWork+168
  oldSize : patch.old.localPart.live.records.length≤26

/-- Preserve the charged Phase-II execution and the actual output
splitters until the whole replacement is assembled. -/
def PhaseStream.Second {S V T : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable S}
    {a b p q : SiteEnd S V G} {whole : Sites tab a b} {part : whole.Local p q}
    {first last : SiteEnd S T G} {forward : Sites tab first last} {n phaseWork : ℕ}
    {patch : ArchivePatch part forward n} {arr : ColumnArray (UpperChain (discretize T G))}
    (stream : PhaseStream patch arr phaseWork) (v : SpliceView)
    {oldTab : CandidateTable V} (prior : Opposite (K:=K) oldTab whole.bands) (back : ColumnArray (UpperChain T)) {next : CandidateTable T}
    (rev : Opposite (K:=K) next forward.bands) : Prop :=
  let bands := (SiteBand.fuse stream.raw).filter (fun b => !b.fringe)
  ∃(core : Opposite (K:=K) next bands), ∃last_ lookup steps,
    SecondTrace (sharpWindows T (discretize S K)) next back core last_ lookup steps ∧
    core.blocks <:+: rev.blocks ∧
    ∃work, LocatedTrace v p.point q.point prior.blocks (SiteBand.fuse stream.raw) core.blocks rev.blocks work part.before.spans part.after.spans ∧
      lookup+steps+work≤phaseWork

private theorem selected_inputs {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
    {a b : SiteEnd S V G} (s : Sites table a b) : s.selected⊆S := by
  have one (z : SiteEnd S V G) : selectionsAt z⊆S := by
    cases z with
    | equality => exact Finset.empty_subset _
    | selected c => exact Finset.singleton_subset_iff.mpr (upperVertices_subset _ c.rays.vertex)
  induction s with
  | done => exact one _
  | step _ _ ih => exact Finset.union_subset (one _) ih

private theorem selection_union {I : Inputs} {d : Bool} {pivot : Point} {L : List Point}
    {a b c e : Finset Point} (old : exclusive I) (left : a⊆(I.side (!d)).toFinset) (right : b⊆(I.side d).toFinset)
    (retained : ∀q∈(I.side (!d)).toFinset,q∈a → q∈interior (upperClosure ((I.replace d pivot L).side d).toFinset) → q∈c)
    (kept : ∀q∈((I.replace d pivot L).side d).toFinset,q∈b → q∈e) :
    PreservesSelections I (I.replace d pivot L) (a∪b) (c∪e) := by
  have sep : Disjoint (I.side (!d)).toFinset (I.side d).toFinset := by cases d;exact old.symm;exact old
  intro g q prior current sel inside
  by_cases side : g=d
  · subst g
    have input := List.mem_toFinset.mpr prior
    have fromEdited := (Finset.mem_union.mp sel).resolve_left (fun h => Finset.disjoint_left.mp sep (left h) input)
    exact Finset.mem_union_right _ (kept q (List.mem_toFinset.mpr current) fromEdited)
  · have other : g=(!d) := by cases g <;> cases d <;> simp_all
    subst g
    have input := List.mem_toFinset.mpr prior
    have fromFixed := (Finset.mem_union.mp sel).resolve_right (fun h => Finset.disjoint_left.mp sep input (right h))
    exact Finset.mem_union_left _ (retained q input fromFixed (by simpa only [Bool.not_not] using inside))

variable {I : Inputs} {d : Bool} {pivot : Point} {L : List Point}
local notation "J" => I.replace d pivot L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

/-- Expose the same archive patch, its publication allowance, and the
geometric premise needed by the bridge potential theorem. Both choices
of edited input use the same coefficient on the stored credits. -/
theorem reestablished_selections (old : exclusive I) {G K : Finset Shortcut} {tab : CandidateTable S}
    {revTab : CandidateTable V} {newTab : CandidateTable T} {a b p q : SiteEnd S V G}
    {whole : Sites tab a b} {part : whole.Local p q} {prior : Opposite (K:=K) revTab whole.bands}
    {arr : ColumnArray (UpperChain (discretize T G))} {back : ColumnArray (UpperChain T)} {csp limit}
    {leftAnchor rightAnchor : Point} (view : SpliceView) (run : part.Complete view prior arr back newTab leftAnchor rightAnchor csp limit) (edit : view.Valid V T)
    (legal : LegalReplace I d pivot L) {entryWork fee}
    (paid : entryWork+limit≤whole.energy+prior.energy+7*(∑z∈S,(phase S V whole.selected z).credit csp)+
      (∑z∈V,(phase V S (prior.selections.image PointCertificate.origin) z).credit csp)+fee) :
    ∃(start stop : SiteEnd S T G) (forward : Sites tab start stop) (reverse : Opposite (K:=K) newTab forward.bands)
      (n phaseWork : ℕ) (patch : ArchivePatch part forward n),
      (∃stream : PhaseStream patch arr phaseWork,stream.Second view prior back reverse) ∧
      p.point.1<q.point.1 ∧ patch.old.Reached leftAnchor rightAnchor ∧ (patch.old.low.point.1<leftAnchor.1 ∧ rightAnchor.1<patch.old.high.point.1) ∧
      start.point=a.point ∧ stop.point=b.point ∧
      PreservesSelections I (J) (whole.selected∪prior.selections.image PointCertificate.origin)
        (forward.selected∪reverse.selections.image PointCertificate.origin) ∧
      PublicationBudget patch.old.localPart.live.records.length patch.window.live.records.length phaseWork
        (forward.energy+reverse.energy+7*(∑z∈S,(phase S T forward.selected z).credit csp)+
          (∑z∈T,(phase T S (reverse.selections.image PointCertificate.origin) z).credit csp)) limit ∧
      ∀rc ec,entryWork+phaseWork+rc*patch.old.localPart.live.records.length+ec*patch.window.live.records.length+
        (ec+1)*archivePotential S T forward.selected (reverse.selections.image PointCertificate.origin) forward.energy reverse.energy csp ≤
        (ec+1)*archivePotential S V whole.selected (prior.selections.image PointCertificate.origin) whole.energy prior.energy csp+
        (ec+1)*(fee+6*((csp+3)*view.fresh.length))+26*rc+170*ec := by
  obtain ⟨initial,raw,pass,z,es,tile,acct,log,_,_,_,_,_,_,core,_,_,_,⟨steps,trace,billed⟩,start,stop,fw,rv,_,lo,hi,_,survived,patch,
    bracket,width,reached,within,flanks,⟨margins,closed,lSource,rSource⟩,span,short,oldSize,budget,keep,charge⟩ := run
  have origins : prior.selections.image PointCertificate.origin⊆V := by
    rintro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    exact upperVertices_subset _ c.rays.vertex
  exact ⟨start,stop,fw,rv,raw.length,_,patch,
    ⟨⟨raw,rfl,initial,pass,z,es,acct,log,tile,margins,closed,lSource,rSource,span,by dsimp only;omega,short,oldSize⟩,
      core,_,_,steps,trace,within,_,flanks,by omega⟩,width,reached,bracket,lo,hi,
    selection_union old (selected_inputs whole) origins keep survived,budget,
    charge view edit legal.shrinking entryWork fee paid⟩

end DCH.Merger.Physical.PaperReplace
