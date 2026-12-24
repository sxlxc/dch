module

public import DCH.Merger.RetainedWindow
public import DCH.Merger.Machine.ScanSavedPass

import Mathlib.Tactic

/-! Phase I and Phase II with the exact continuation tape. The public selection and cost statements refer to the repaired archive carrying those very splitters. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter GuardIndex Physical.PaperReplace Physical.PaperReplace.EqualityIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {oldTab : CandidateTable V} {rows : CandidateTable T} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "D" => discretize S K

def Sites.Local.Taped {a b p q : Old} {all : Sites table a b} (s : all.Local p q) (v : SpliceView) (prior : Opposite (K:=K) oldTab all.bands)
    (arr : ColumnArray (UpperChain U)) (back : ColumnArray (UpperChain T)) (rows : CandidateTable T) (l r : Point) (csp limit : ℕ) : Prop :=
  ∃ (start stop : New) (forward : Sites table start stop) (reverse : Opposite (K:=K) rows forward.bands)
      (n work : ℕ) (patch : ArchivePatch s forward n) (stream : PhaseStream patch arr work),
    PassTape s.live stream.initial arr stream.raw stream.expenses patch.window.live.slots ∧
    stream.Second v prior back reverse ∧ start.point=a.point ∧ stop.point=b.point ∧
    patch.old.Reached l r ∧ (patch.old.low.point.1<l.1 ∧ r.1<patch.old.high.point.1) ∧
    (∀u∈S,u∈all.selected → u∈interior (upperClosure T) → u∈forward.selected) ∧
    (∀u∈T,u∈prior.selections.image PointCertificate.origin → u∈reverse.selections.image PointCertificate.origin) ∧
    PublicationBudget patch.old.localPart.live.records.length patch.window.live.records.length work
      (forward.energy+reverse.energy+7*(∑z∈S,(phase S T forward.selected z).credit csp)+
        (∑z∈T,(phase T S (reverse.selections.image PointCertificate.origin) z).credit csp)) limit

theorem Sites.Repaired.save_patch {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) {arr : ColumnArray (UpperChain U)} {back : ColumnArray (UpperChain T)} {csp limit : ℕ}
    (run : Sites.Repaired s arr back rows K csp limit) (large : 37≤csp) (model : RoofSite S T U G a.point.1 b.point.1) :
    s.Taped v prior arr back rows l r csp (limit+prior.energy+(19+3*csp)*v.fresh.length+834+4*(∑ t∈S, (phase S V all.selected t).credit csp)+(∑ t∈V, (phase V S (prior.selections.image PointCertificate.origin) t).credit csp)) := by
  obtain ⟨start,raw,pass,z,es,_,tile,account,log,saved,eqs,_,kept,_,_,out,last,look,second,effort,cover,paid,bound⟩ := run
  obtain ⟨core,steps,trace,spent⟩ := paid.trace
  have energy : core.energy≤effort := by omega
  obtain ⟨tokens,book,replay⟩ := pass_read_tape account
  obtain ⟨w⟩ := h.window model pass tile saved core
  obtain ⟨result,installed⟩ := w.install book
  have settled := result.settle h kept csp large
  have bank := result.stored
  have factor : 2*((8+csp)*v.fresh.length+417)+(csp+3)*v.fresh.length=(19+3*csp)*v.fresh.length+834 := by ring
  have short := (Sites.choice_size s h.edit h.left h.right h.first h.last (Finset.union_comm S V ▸ h.oldGP)
    h.oldDis.symm h.cuts h.shrink h.owners h.owned h.separate h.apart h.spaced).1
  obtain ⟨oldCount,newCount⟩ := result.patch.publication_volume account short
  let view := arr.splitSites s.live.cuts
  let work := view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+
    SplitArray.potential view.last.keys.size+z.rounds+z.visits+z.rayWork+look+
    (effort-core.energy)+SplitArray.potential last.keys.size+result.work
  obtain ⟨margin,closed,low,high⟩ := result.closed
  have span : result.patch.low.point.1<result.patch.high.point.1 := by
    rw [result.patch.lowColumn,result.patch.highColumn]
    exact ((result.patch.old.left.sites table).order.trans_lt h.width).trans_le (result.patch.old.right.sites table).order
  have produced := account.output_volume
  have small : raw.length≤work+168 := by dsimp only [work,view];omega
  let stream : PhaseStream result.patch arr work :=
    ⟨raw,rfl,start,pass,z,es,account,log,tile,margin,closed,low,high,span,
      by dsimp only [work,view];omega,small,oldCount⟩
  refine ⟨result.start,result.stop_,result.forward,result.reverse,_,work,result.patch,stream,?_,?_,
    result.source.1,result.source.2,result.reached,result.bracket,?_,result.survived,?_⟩
  · rw [installed]
    exact replay
  · exact ⟨core,last,look,steps,trace,result.within,result.work,result.trace,by dsimp only [work];omega⟩
  · intro u _ old inside
    rw [result.marks]
    by_cases m : u∈s.live.selected
    · exact Finset.mem_union_right _ (kept u m inside)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨old,m⟩)
  · dsimp only [work,view] at bound settled ⊢
    rw [←result.marks] at bound
    exact publication_budget oldCount (by omega) (by omega)

end DCH.Merger.Historical
