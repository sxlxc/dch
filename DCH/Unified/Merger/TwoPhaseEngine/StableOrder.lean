module
public import DCH.Unified.Merger.TwoPhaseEngine.OrderedPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp PhysMergerStep Historical Overlay
open scoped Classical

variable {S V : Finset Point} {H L : Finset Shortcut} {v : SpliceView} {τ σ : Params}
  {bs : List (SiteBand S V H)} {rows hist : List (Bool × SiteData)}

private theorem flags_eq (one : bs.Forall₂ (HistoricalRow τ v L) rows)
    (two : bs.Forall₂ (HistoricalRow τ v L) hist) :
    rows.map Prod.fst = hist.map Prod.fst := by
  induction one generalizing hist with
  | nil => cases two;rfl
  | @cons a x _ _ head _ ih =>
    cases two with
    | @cons _ y _ _ other tail =>
      rw [List.map_cons,List.map_cons,ih tail]
      obtain ⟨d,z⟩ := x
      obtain ⟨e,w⟩ := y
      cases a with
      | ordinary a => cases a <;> cases d <;> cases e <;> first | rfl | contradiction
      | reversed a b =>
        cases a <;> cases b <;> cases d <;> cases e <;> first | rfl | contradiction

private theorem merge_unique (flags : rows.map Prod.fst = hist.map Prod.fst)
    (fw : stream false rows = stream false hist)
    (bw : stream true rows = stream true hist) : rows = hist := by
  induction rows generalizing hist with
  | nil => simpa using flags.symm
  | cons z zs ih =>
    cases hist with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨d,z⟩ := z
      obtain ⟨e,w⟩ := w
      obtain ⟨rfl,more⟩ := List.cons.inj flags
      cases d
      · obtain ⟨rfl,tail⟩ := List.cons.inj fw
        exact congrArg (_ :: ·) (ih more tail bw)
      obtain ⟨rfl,tail⟩ := List.cons.inj bw
      exact congrArg (_ :: ·) (ih more fw tail)

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool} {p : Point}
  {xs : List Point} {f : Heap} {src : StageSource r I J K G b flip p xs f}
  {e : EngineInput τ src} {t : Opening.Mem} {y : State} {m : ℕ} {gone : Finset ℕ}

open Opening SideQueue

/-- Reinterpret the very same open handles at a different perturbation level.
No second run or new choice of physical rows occurs here. -/
theorem OpenOrder.transfer (o : OpenOrder e t y hist m gone) (e' : EngineInput σ src)
    (same : e.rows = e'.rows) (state : e.state = e'.state) :
    OpenOrder e' t y hist m gone ∧
      (JoinedColors e'.w.faces.part.live (e'.sites.map reset) →
        OpeningHistory σ e'.w.faces.part.live (hist.map Prod.snd)) := by
  obtain ⟨table,batch⟩ := o.opened
  have rev := o.reverse
  rw [same] at batch rev
  obtain ⟨ys,al,fw,bw,colors⟩ := opened_rows _ e'.aligned batch
  have eq := (flags_eq e.aligned o.aligned).symm.trans
    ((congrArg (List.map Prod.fst) same).trans (flags_eq e'.aligned al))
  obtain rfl := merge_unique eq fw.symm (rev.trans bw.symm)
  have ids : e.toSlab.ids = e'.toSlab.ids := by simp only [Slab.ids,Slab.sites,same]
  refine ⟨⟨al,o.ids.trans ids,ids ▸ o.order,by rw [←state];exact o.keys,?_,o.work,
    by rw [←ids];exact o.head,by rw [←state];exact o.keep,⟨table,batch⟩,?_,rev,o.live,?_⟩,colors⟩
  · rw [←state,Slab.footprint,Slab.sites,←same]
    exact o.away
  · rw [←same];exact o.cursorTable
  rw [←same];exact o.bill

end DCH.Unified.Merger.TwoPhaseEngine
